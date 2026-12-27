"""Check the printed masks, theorem labels, references and spectral conventions."""
from pathlib import Path
from hashlib import sha256
import re
here=Path(__file__).resolve().parent
paper=(here/'paper.tex').read_text(encoding='utf-8')
grid=(here/'check-bidirectional.py').read_text(encoding='utf-8')
def allgroups(pattern,text):
    return re.findall(pattern,text)
assert r'\input' not in paper and r'\include{' not in paper
for name in 'PQ':
    s=allgroups(name+r'=\(([\d,]+)\)',paper)
    code=allgroups(name+r' = mat\(\[([\d, ]+)\], 6\)',grid)
    assert s==[v.replace(' ','') for v in code] and len(s)==1
rows=allgroups(r'\\texttt\{([a-f\d ]{47})\}',paper)
assert len(rows)==6 and rows==grid.split('certificate = """')[1].split('"""')[0].strip().splitlines()
keys=allgroups(r'\\label\{([^}]+)\}',paper)
refs=allgroups(r'\\(?:eq)?ref\{([^}]+)\}',paper)
assert len(keys)==len(set(keys)) and not(set(refs)-set(keys))
cites=allgroups(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}',paper)
bib=allgroups(r'\\bibitem\{([^}]+)\}',paper)
assert set(cites)==set(bib) and len(bib)==len(set(bib))
expected=['sq:main','sq:general','sq:integral','thm:oblique-binary','sq:growth-criterion',
          'sq:centralizer','sq:entropy-criterion','sq:oblique-cert','sq:rigidity','sq:hecke-main',
          'sq:rll-test','sq:shift-threshold','sq:extra-transposition','sq:second-prime','sq:no-fixed-pool']
assert set(expected)<=set(keys)
assert 'rational parameters' in paper and 'all parameters are nonzero' in paper
assert r'\xi\in\mathbb Q\setminus\mathbb Z' in paper
assert r'X=3I+4P+6T' in paper
assert paper.index(r'\section*{Acknowledgment}')<paper.index(r'\begin{thebibliography}')
print('Labels',len(keys),'bibliography items',len(bib),'hexadecimal rows',len(rows),'PASS')
for name in ['paper.tex','paper.pdf']:
    digest=sha256((here/name).read_bytes()).hexdigest()
    print(name,digest)