# The OEIS A303762 identity

For every n ≥ 0, A303762(n) is the product of the primes indexed by the set bits of A303769(n), with bit 0 indexing the prime 2. This proves the formula listed as conjectural in [A303762](https://oeis.org/A303762).

## Proof idea

Use a synchronous finite automaton S on pairs of base-4 numerals (least significant digits first) as a certificate of the next mask. A second automaton L on pairs encodes the strict history. No assumption about the correctness of these automata is made: Lean checks finite transition invariants and then inducts over arbitrary words. The induction proves that S has a next step at every reached endpoint; a step changes just one bit; and for each S(x,y), L(z,y) holds exactly when L(z,x) or z=x. Padding by high zero digits preserves both relations. Initially L(z,0) never holds and S(0,1) holds.

The greedy certificate shows that on an up-step every submask is used, and every smaller admissible on-toggle is used. On a down-step deleting bit i, an unused submask z of x must have x XOR z ≥ 2^i. Thus z omits some bit j≥i. Every divisor of the squarefree prime product for x is exactly the product for a subset of its bits. Omitting prime j leaves a product at most as large as omitting prime i; this compares against all divisors, not only one-prime deletions. On an up-step the least free bit corresponds to the least admissible prime. A finite pigeonhole argument checks the bound in the registered bit search. Induction now identifies the complete reversed histories, term by term.

## Attribution and status

Antti Karttunen is credited by OEIS for A303762; see also [A303769](https://oeis.org/A303769) and [A019565](https://oeis.org/A019565). The registered Lean statement credits @max-otc, [upstream PR 57254](https://github.com/lefttosolve2/open-math-agents/pull/57254). The finite-state certificate, argument and Lean proof were produced by Hermes for my-other-github-account. No claim of priority or exhaustive literature search. The modular proof was checked with Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, with standard axioms propext, Classical.choice and Quot.sound. Local verification is not a hosted verdict.

## Replay

The single-file proof is `oeis-a303762.lean`. At lefttosolve2/open-math-agents commit 3d7f917d989fadd924b0afbdfcfb32d9eee42e68 copy it to `proofs/oeis-a303762.lean` and run `bash tools/check.sh proofs/oeis-a303762.lean verdict.json` with the ordinary pinned formal-conjectures environment (9097e2f90e66d2f6244209cb1c07f7120d17ec53). `statement.lean` is a byte-preserving copy of the registered upstream target. The `modular/` directory is the working proof divided into locally checked modules; run `bash replay-modular.sh` under `lake env` in the pinned environment. Only the finite tables participate in the proof, not the Python discovery step.
