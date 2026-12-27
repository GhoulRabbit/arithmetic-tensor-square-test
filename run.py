"""Run the independent finite computations with assertions enabled."""
from pathlib import Path
import hashlib,subprocess,sys
import numpy
root=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run Python with assertions enabled.")
def run():
    print('Python',sys.version.split()[0],'NumPy',numpy.__version__,flush=True)
    for name in ['check-source.py','check-bidirectional.py','check.py','check-hecke.py','check-rll.py',
                 'check-dual.py','check-delay.py']:
        print('\n'+name,'SHA256',hashlib.sha256((root/name).read_bytes()).hexdigest(),flush=True)
        p=subprocess.run([sys.executable,'-E',name],cwd=root,check=True,
                         stdout=subprocess.PIPE,text=True,
                         creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
        print(p.stdout.strip(),flush=True)
    print('\nAll finite checks passed. The general arguments are in the paper.',flush=True)
if __name__=='__main__':run()
