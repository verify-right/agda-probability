# Summation by parts

For signed integer weights `a₁, …, aₙ` and integer values `b₁, …, bₙ`,
write `Pᵢ = a₁ + ⋯ + aᵢ` and put `bₙ₊₁ = 0`. Then

\[
  \sum_i a_i b_i = \sum_i P_i(b_i-b_{i+1}).
\]

`Probability.Abel.summation-by-parts` proves this identity for a finite list
of pairs. `weighted-nonnegative` proves the right side is nonnegative when
every prefix `Pᵢ` and difference `bᵢ - bᵢ₊₁` is nonnegative. Taking each
`aᵢ` as the difference of two finite distributions' weights transfers an
expectation inequality for decreasing nonnegative integer observables. The
identity does not require the weights to be probabilities or to have equal
totals.

This is the finite summation-by-parts identity; see
[Abel's summation formula](https://encyclopediaofmath.org/wiki/Abel_transformation).

`expectation-difference` applies the identity to two lists of unnormalized
integer masses with the same observable. `expectation-transfer` derives the
comparison directly from the prefix and monotonicity conditions; no
normalization or probabilistic independence is assumed.
