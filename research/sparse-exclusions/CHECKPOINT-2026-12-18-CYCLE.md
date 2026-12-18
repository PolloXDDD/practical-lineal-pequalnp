# 2026-12-18: recover the circulant no-overlap control

[Cycle recognition and fixed-state solving](AFFINE-CYCLE.md) now
decide the earlier no-overlap circulant control without supplied
ordering. Full support certification follows local graph recognition.
Brute force, the previous generic affine solver, witness verification,
and edited-support rejection are tested separately.

Next find inputs with equivalent sparse parity structure but no
recognizable cyclic order, or measure which homologous fixed offsets
have unique local signatures without requiring a bespoke table.
