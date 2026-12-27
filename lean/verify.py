"""Rebuild the Lean 4.19.0 proofs in a fresh temporary directory."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
modules = ["Register", "Blocks", "Orbit", "Lift", "Bilateral", "Change", "Improvement"]
lean = os.environ.get("LEAN157_LEAN", "lean")
env = dict(os.environ, LEAN_NUM_THREADS="1")
flags = (subprocess.CREATE_NO_WINDOW | subprocess.BELOW_NORMAL_PRIORITY_CLASS
         if os.name == "nt" else 0)
def invoke(args, cwd):
    p = subprocess.run([lean, *args], cwd=cwd, env=env, creationflags=flags,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = p.stdout.decode("utf8", "replace").replace("\r", "").strip()
    if p.returncode or re.search(r"\b(?:warning|error):", out):
        raise RuntimeError(out)
    return out

def check():
    with tempfile.TemporaryDirectory(prefix="register-") as folder:
        paths = [folder]
        if "LEAN157_MATHLIB" in env:
            math = Path(env["LEAN157_MATHLIB"]).resolve()
            for p in [math, *sorted((math/".lake/packages").iterdir())]:
                dep = p/".lake/build/lib/lean"
                if dep.is_dir():
                    paths.append(str(dep))
        elif env.get("LEAN_PATH"):
            paths.append(env["LEAN_PATH"])
        env["LEAN_PATH"] = os.pathsep.join(paths)
        version = invoke(["--version"], folder)
        if "version 4.19.0" not in version:
            raise RuntimeError(version)
        print(version, flush=True)
        for module in modules:
            src = root/(module+".lean")
            code = src.read_text(encoding="utf8")
            if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|skipKernelTC|ofReduceBool|sorryAx)\b", code):
                raise ValueError(src.name)
            shutil.copyfile(src, Path(folder)/src.name)
            out = invoke(["-j","1","-DwarningAsError=true","-o",module+".olean",src.name],folder)
            if not (Path(folder)/(module+".olean")).is_file():
                raise RuntimeError(module)
            checked = re.findall(r"^#print axioms (\S+)",code,re.M)
            if not checked:
                raise ValueError("Missing dependency check for "+module)
            for name in checked:
                match = re.search(re.escape("'"+name+"' depends on axioms: ")+r"\[([^\]]*)\]",out)
                if not match or not set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
                    raise ValueError(out)
            print(src.name,hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
            print(out,flush=True)
        print("All modules rebuilt. All displayed dependencies passed.",flush=True)

if __name__ == "__main__":
    check()

