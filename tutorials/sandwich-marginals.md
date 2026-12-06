# Bounding expectations with local information

Suppose two random pairs have the same distribution in each coordinate. Must
they have the same probability that both coordinates are one? Predict the
answer before reading the example.

Let the reference pair be `(B, B)` and the target pair be `(B, 1 − B)`,
where `B` is a fair bit. Each coordinate is fair in both pairs, but
`Pr[B = 1 and B = 1] = 1/2` for the reference pair and the corresponding
probability is zero for the target pair. One-coordinate marginals do not
specify the joint law.

The expected **sum** of the coordinates is nevertheless one in both cases.
The sum uses only one-coordinate functions, and linearity lets us compare
those functions separately. [SandwichExample.agda](../src/Probability/SandwichExample.agda)
checks the same calculation using two outcomes of weight one. Its totals are
therefore twice the probabilities: `joint-reference` is one and `joint-target`
is zero. `feature-match` derives equality of coordinate expectations from
matching pushforward weights, and `sum-bounds` applies the general sandwich
certificate.

## From local features to a bound

For finite weighted spaces `u` and `v`, let `pₖ` and `qₖ` extract corresponding
local observations. If the pushforward weights agree, every function `fₖ` of
that observation has the same expectation:

```text
map pₖ u = map qₖ v
Eᵤ[fₖ ∘ pₖ] = Eᵥ[fₖ ∘ qₖ].
```

This is [Sandwich.marginal-feature](../src/Probability/Sandwich.agda), obtained
by applying `Weights.E-map` on both sides. If the lower and upper functions are
finite sums of such features, `feature-sum` transfers their expectations.
Given pointwise bounds `lower ≤ g ≤ upper` on the target space and nonnegative
target weights, `feature-bounds` then proves

```text
Eᵤ[lower] ≤ Eᵥ[g] ≤ Eᵤ[upper].
```

The spaces may have different sizes, and the weights need not be normalized.
For probability bounds use distributions with total weight one. Matching each
local marginal is essential; matching only individual coordinates does not
transfer a feature that depends jointly on several coordinates. Negative weights
also invalidate expectation monotonicity.

If matching is approximate, `bounds-with-errors` assumes the two one-sided
comparisons `Eᵤ[lower] ≤ Eᵥ[lower] + εₗ` and
`Eᵥ[upper] ≤ Eᵤ[upper] + εᵤ`. It obtains the same sandwich with these errors
on the corresponding sides. No independence or subtraction is required.

These are finite ordered-semiring counterparts of the expectation argument in
Gopalan, O'Donnell, Wu and Zuckerman, [*Fooling Functions of Halfspaces under
Product Distributions*, Proposition 2.3](https://arxiv.org/abs/1001.1593).
They do not construct the paper's sandwiching polynomials or prove its
pseudorandomness applications.

In [OneTimePadSandwich.agda](../src/Probability/OneTimePadSandwich.agda),
one uniformly chosen key bit encrypts two message bits by XOR. Compare
messages `(0,0)` and `(0,1)` using the same key for each pair. Each individual
ciphertext bit has the same marginal in both experiments. The event that at
least one ciphertext bit is one has count 1 out of 2 keys in the first
experiment and 2 out of 2 in the second. `certificate` bounds the second
count using the first bit as a lower feature and the sum of both bits as an
upper feature. This is a finite key-reuse example, not a proof of security
for an encryption implementation. For the one-time pad and perfect secrecy,
see Arora and Barak, [*Computational Complexity*, Definition 9.1](https://theory.cs.princeton.edu/complexity/ab_cryptochap.pdf).

**Exercise.** Replace the second coordinate of the target pair with `B`. Which
joint probabilities then agree? Which hypothesis of `feature-bounds` changes?
