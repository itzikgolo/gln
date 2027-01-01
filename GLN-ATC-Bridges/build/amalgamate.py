import re, sys
from pathlib import Path
g = Path(sys.argv[1]) if len(sys.argv)>1 else Path("gln")
outdir=Path(sys.argv[2]) if len(sys.argv)>2 else Path("work")
pre=(g/'Challenge.lean').read_text().split('section\nnew_file')[0]
seen=set()
def visit(name):
    p=g/(name.replace('.','/')+'.lean')
    if name in seen or not p.is_file():return
    seen.add(name)
    s=p.read_text()
    for dep in re.findall(r'^import ([.\w]+)',s,re.M): visit(dep)
    s=re.sub(r'^import .*?$','',s,flags=re.M)
    x=len(re.findall(r'^(?:noncomputable )?section *$',s,re.M))-len(re.findall(r'^end *$',s,re.M))
    parts.append('-- '+name+'\nsection\nnew_file\n'+s+'\n'+('end\n'*(1+x)))
for key,roots in [('GLNBase',['Sheaves.Reduction.Defs','Sheaves.Reduction.Length','Statement.Codes']),('GLNCover',['Integers.ThetaCode'])]:
    parts=[pre if key=='GLNBase' else pre.replace('import Mathlib','import GLNBase').split('section\nopen Lean')[0]]
    for root in roots: visit('GaussianModel.Foundations.'+root)
    (outdir/(key+'.lean')).write_text('\n'.join(parts))
    print(key,len(parts)-1)
