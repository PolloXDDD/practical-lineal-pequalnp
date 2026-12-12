"""Replay the earlier word-program benchmarks on the six-name program."""
from ..word.bench import main
from .program import execute
from .solver import solve

if __name__ == "__main__":
    main(execute, solve)
