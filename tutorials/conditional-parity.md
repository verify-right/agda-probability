# Parity after fixing a sampled coordinate

Choose a weight-two binary word of length four, conditioned on its first
coordinate being one. The other one can occupy any of three positions.
Suppose the first coordinate and two of the remaining positions belong to a
mask. The mask overlap is odd only when the other one is outside the mask,
so this happens in one of the three conditioned words. The remaining
three-coordinate overlap is odd in the other two cases.

`Probability.ConditionalParity.forced-present-odd` proves this parity flip
for any mask on the remaining coordinates. `forced-present-total` counts
the conditioning event as `C(n,r)`, where `r` ones remain among `n`
coordinates. `forced-histogram` expresses the odd numerator as that shell
count minus the existing odd-overlap histogram. Thus, when `r ≤ n`, dividing
by the positive shell size gives the corresponding conditional probability.
The checked example has numerator 1 and denominator 3.

This is a finite counting step related to Appendix A.1 of
[*HQC Beyond the BSC*](https://eprint.iacr.org/2025/648). The basic theorem
fixes the first coordinate and assumes the mask contains it. It does not assume independence
between the remaining coordinates or prove the paper's decoder-error
probabilities.

`forced-present` and `forced-absent` establish the tail law for any Boolean
observation. `forced-present-outside` shows that forcing a selected position
outside the mask leaves parity unchanged; `forced-absent-odd` shows the same
when the position is absent, whether or not it belongs to the mask. The
parity-flip and conditioning-count proofs reuse the general tail law.

`ConditionalParityPermutation.forced-any-histogram` moves the selected
coordinate to the first position with a transposition, using invariance of
word counts under coordinate permutations. It gives the same explicit
histogram for any selected coordinate in the mask. Its four-position
example forces the second coordinate and checks numerator 2 and conditioning
count 3. `forced-any-total` proves the denominator for every coordinate;
`forced-any-partition` relates it to the numerator and complementary tail
count without division.

`FilteredParity.partition` gives a separate, exact partition for a filtered
bit modeled as `success XOR noise`: it is one either when success holds and
noise is zero, or when success fails and noise is one. `conditional` rewrites
the two joint masses as conditional probabilities times their conditioning
masses. It requires both conditioning masses to be nonzero and does not
require independence. This is the finite algebra behind equation (3) of the
paper. `estimated-error` instantiates it for the error obtained by XORing
the received bit with any decoded bit: decoder failure and the original
channel error determine that estimate. Evaluating the conditional terms for
a particular decoder remains separate. The checked example uses perfectly
anticorrelated bits to show that the identity does not rely on independence.

The same coordinate transport proves `forced-any-outside` and `absent-any`.
The first preserves tail parity when the forced coordinate lies outside the
mask; the second does so when the coordinate is absent, for any mask. Their
four-position examples have counts 2 and 1 respectively.
`absent-any-total` counts the conditioning event for an absent coordinate as
`C(n,r)`, matching the tail count. In the example the absent-coordinate odd
count is 1 and its conditioning count is 3.

For a uniform law on a nonempty finite space, `Conditional.uniform-given-count`
proves `Pr[A | B] · |B| = |A ∩ B|` when `Pr[B]` is nonzero. The ambient
space size cancels, so the identity applies directly once an enumeration
connects the event counts to the word counts above. A four-outcome example
computes `Pr[A | B] = 1/3`.
`ConditionalList.given-count` applies this identity to an explicitly
listed, nonempty sample space. List occurrences are equiprobable, so a
repeated entry is counted repeatedly; a duplicate-free enumeration gives
the uniform law on its elements.

`ConditionalWord.Absent.probability-count` connects the arbitrary-coordinate
absent-bit count to the actual uniform word law, assuming the conditioning
event has nonzero probability. The four-bit example checks the normalized
conditional probability `1/3` directly.
`ConditionalWord.Present.in-mask` and `outside-mask` give the corresponding
conditional probability identities when the selected coordinate is present.
They require a nonzero conditioning probability and distinguish whether the
coordinate belongs to the parity mask. Both four-bit examples have numerator
2 and conditioning count 3.
`ConditionalList.uniform-count` gives the corresponding unconditional law:
the event probability times the list length equals its occurrence count.

`ParityOrder.cross-bias→probability` compares two rational probabilities from
denominator-cleared bias identities and a strict natural-number
cross-product inequality. The denominators are natural counts; the theorem
does not divide by them or assume their positivity.
