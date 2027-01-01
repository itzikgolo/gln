#!/usr/bin/env python3
# בס״ד
"""Recheck with lean on PATH and Mathlib on LEAN_PATH. Dependencies are read only."""
from pathlib import Path
import argparse, subprocess, os, re, sys, tempfile
root = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser()
parser.add_argument("gln", nargs="?", type=Path, help="GLn checkout at 9924a353")
parser.add_argument("--portable", action="store_true", help="check only the Mathlib part")
parser.add_argument("--upstream", action="store_true", help="use GLn .oleans already on LEAN_PATH")
parser.add_argument("--output", type=Path, help="new directory for generated files")
args=parser.parse_args()
g = args.gln.resolve() if args.gln else None
if not args.portable and not args.upstream and not g:
    parser.error("supply the gln checkout or choose --portable or --upstream")
if args.output:
    work = args.output.resolve()
    work.mkdir(parents=True,exist_ok=False)
else:
    work = Path(tempfile.mkdtemp(prefix='prime-return-'))
print("Build directory", work, flush=True)
env = os.environ.copy()
# Use absolute paths before changing cwd.
paths=[str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
env["LEAN_PATH"] = os.pathsep.join([str(work),*paths])
version=subprocess.check_output(["lean","--version"],env=env,text=True)
print(version,flush=True)
if "4.34.1" not in version:
    raise SystemExit("Use Lean 4.34.1 with Mathlib v4.34.1.")
def check(name,src=None,j=3):
    print("Checking",name,flush=True)
    path=work/(name+".lean")
    if src is not None: path.write_text(src)
    cp=subprocess.run(["lean","-j"+str(j),"-o",name+".olean",name+".lean"],
                      cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (work/(name+".log")).write_text(cp.stdout)
    print(cp.stdout,flush=True)
    if cp.returncode: raise SystemExit(cp.returncode)
    if "sorryAx" in cp.stdout: raise SystemExit("unexpected unfinished proof")
    for listing in re.findall(r'depends on axioms: \[([^\]]*)\]',cp.stdout):
        extra=set(listing.split(", ")) - {"propext","Classical.choice","Quot.sound"}
        if extra: raise SystemExit("unexpected axioms "+repr(extra))
def local(name):
    return (root/(name+".lean")).read_text()
for name in ["ReturnKernel","Phase","Circle","Twists","Completion","Satake","Orbit277","Pack277"]:
    check(name,local(name))
if args.portable: raise SystemExit(0)
native=local("ThetaGLN")
if not args.upstream:
    subprocess.run([sys.executable,str(root/"build"/"amalgamate.py"),str(g),str(work)],check=True)
    imports=(root/"build"/"Imports.txt").read_text()
    base=(work/"GLNBase.lean").read_text().replace("import Mathlib\n",imports,1)
    check("GLNBase",base,4)
    native=re.sub(r"^import GaussianModel.*\n","",native,flags=re.M)
    native=native.replace("import Circle\n","import Circle\nimport GLNBase\n")
check("ThetaGLN",native)
for name in ["Marked","Questions","Examples"]:
    check(name,local(name))
if (root/"Canonical.lean").exists():
    src=local("Canonical")
    if not args.upstream:
        subprocess.run([sys.executable,str(root/"build"/"cover.py"),str(work)],check=True)
        check("GLNFlag",j=4)
        check("GLNCover",j=4)
        src=src.replace("import GaussianModel.Foundations.Integers.ThetaCode","import GLNCover")
    check("Canonical",src)
    check("Audit",(root/"build"/"Audit.lean").read_text())
print("All selected checks passed.")
