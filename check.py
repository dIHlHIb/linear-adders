"""Run all integer and truth-table tests in this process."""
import runpy
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions to verify the examples.")

def check(name, expected):
    output = StringIO()
    with redirect_stdout(output):
        runpy.run_path(str(Path(__file__).with_name(name + ".py")), run_name="__main__")
    lines = output.getvalue().splitlines()
    for line in expected:
        assert line in lines, (name, line)
    print(name, *lines, sep="\n  ")

check("truth", ["2 False 87380", "2 True 87380", "4 False 87380", "paths 750"])
check("boundaries", ["n q force gates depth boundaries 128 8 False 1574 21 16512",
                     "split path 303 14 304"])
check("capacity", ["R 512 base 2048 split checks 85604",
                   "R 1024 base 4096 split checks 171620", "binary lengths checked 1020"])
check("independent", ["raw prefix checks 87384", "transfer checks 2916",
                      "R cases cached 8192 53 1279"])
print("PASS")
