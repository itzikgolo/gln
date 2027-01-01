# Keep the simp scope of the original files when batching mutually independent GLn modules.
from pathlib import Path
import sys
d=Path(sys.argv[1])
text=(d/"GLNCover.lean").read_text()
imports="""import GLNBase
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Algebra.Order.Monoid.Lex
import Mathlib.NumberTheory.Chebyshev
"""
head,tail=text.split('-- GaussianModel.Foundations.Ultralimits.Quotient',1)
(d/"GLNFlag.lean").write_text(head.replace("import GLNBase\n",imports))
options=text.split("-- GaussianModel.Foundations.")[0].split("import GLNBase")[1]
s="import GLNFlag\nimport Mathlib.Algebra.Order.Monoid.Prod\n"+options+"-- GaussianModel.Foundations.Ultralimits.Quotient"+tail
for start,attr in [("theorem rank_sup_add_inf (X Y : L.Sub ι) : r.rank", "GaussianFoundations.Lin.Sub.fun_neg_mem_iff"),("theorem deg_bot (D : ι → L.Div)", "GaussianFoundations.deg_bot")]:
    assert s.count(start)==1
    s=s.replace(start,"attribute [-simp] "+attr+" in\n"+start)
(d/"GLNCover.lean").write_text(s)
