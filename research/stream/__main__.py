"""Print the decision for one valid raw file on standard input."""
import sys

from .machine import execute

print("SAT" if execute(sys.stdin.buffer.read()).answer else "UNSAT")
