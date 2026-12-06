# Even shells of fixed-weight differences

If two binary words have the same weight `r`, their XOR has even weight.
For example, the difference between `1100` and `1010` is `0110`, of weight
two. More precisely, the difference has weight `2j` for some `j ≤ r`.

`Probability.EvenShells.pair-member` derives this fact from the exact
fixed-weight difference characterization. `union-count` bounds the number
of words in all shells of weights `0, 2, ..., 2r` by
`Σ_{j=0}^r C(n,2j)`. It uses the union bound and the existing exact count
for each weight shell. `difference-bound` gives the same upper bound for any
decidable collection whose members are differences of two weight-`r` words.
For `n = 4` and `r = 1`, the union has `1 + 6 = 7` words.

The bound is a combinatorial ingredient in the key-aware error-set count of
[*HQC Beyond the BSC*](https://eprint.iacr.org/2025/648), Theorem 1. It is
an upper bound: not every even shell in the sum must be attainable for every
choice of `n` and `r`.

`vector-union-count` transfers the bound to the finite vector enumeration
used for constrained tuple images. It reuses the pointwise enumeration
equivalence rather than repeating the shell count.
