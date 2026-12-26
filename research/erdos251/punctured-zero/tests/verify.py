"""Run the four reproducible computations in separate processes."""
from pathlib import Path
import sys
import subprocess

if not __debug__:raise RuntimeError('Enable Python assertions.')
root=Path(__file__).resolve().parent
for filename in ('windows.py','counts.py','thinning.py','replacements.py'):
    subprocess.run([sys.executable,'-B',str(root/filename)],check=True,cwd=root)
print('All finite tests passed.')
