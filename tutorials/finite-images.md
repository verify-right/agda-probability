# Counting possible outputs

How many distinct parity bits can arise from two-bit words of weight one?
The inputs are `01` and `10`; both have parity `1`. There is one possible
output and two inputs. The map need not be injective for its image to be no
larger than its input set.

`Probability.Finite.Map.restricted-image-bound` proves this counting
principle for finite setoids. A Boolean predicate selects valid inputs and
another selects outputs. Every selected output must have a selected
preimage. The map and input predicate must respect the setoid equalities.
Counting fibres shows that each selected output contributes at least one
input; exchanging the two finite sums counts each selected input once.
Overlapping fibres cause no difficulty.

The [checked parity example](../src/Probability/FiniteImageExample.agda)
uses the two weight-one words above. The theorem also applies when inputs
are tuples of fixed-weight error components and outputs are their combined
errors; each output can have many component representations. Such a bound
is the counting step used in Lemma 4 of [*HQC Beyond the BSC*](https://eprint.iacr.org/2025/648).
Instantiating the actual HQC component map and evaluating its input count
are separate obligations.

`Probability.TupleImages.Bound.image-bound` handles a common special case:
each position in a finite input tuple has its own admissibility predicate.
It factors the number of valid tuples into the product of the individual
counts using `Probability.Finite.sum-product`, then applies the image bound.
The [two-bit example](../src/Probability/TupleImageExample.agda) constrains
the second input to zero and bounds the possible odd parity outputs.
`TupleImages.Enumerated` constructs the image predicate by finite search,
proves that it contains exactly the outputs of valid tuples, and supplies
the same bound. The HQC difference-count proof uses this construction.
`valid-at` extracts the constraint at any chosen position from a valid
tuple; this is useful when transforming tuple components.

`Probability.WordEnumeration.sum-words` relates the finite-setoid enumeration
of Boolean vectors to the existing enumeration of functional words, for any
observation that respects pointwise equality. Its `weight-count` corollary
therefore reuses the established fixed-weight count `C(n,w)` for vector
inputs. For example, there are six weight-two vectors of length four.
`fixed-vector` constructs a vector with `w` leading ones whenever `w ≤ n`;
`fixed-vector-weight` verifies its weight. At `n = 4` and `w = 2`, it
computes to `1100`.

As an exercise, replace parity by the first bit. Which two output values
occur, and what changes in the preimage proof?
