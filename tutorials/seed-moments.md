# Core events in finite moment bounds

The seed-free moment bound in `Probability.SeedMoment` follows the finite
counting idea of Harel, Mousset and Samotij, [Lemma 3.7](https://arxiv.org/abs/1904.08212).
An edge tuple describes the event that all its edges occur. Its core is
*good* when the unnormalized first moment after requiring that event is at
most a chosen multiple of the event's mass. This definition also handles
zero-mass events without division.

`good-core-cong` proves that two tuples with the same containment event
have the same goodness test. Thus a repeated edge or an adjacent swap does
not change goodness, as `good-core-repeat` and `good-core-swap` show. This
permits identifying equivalent descriptions before a union bound, provided
the chosen representatives still cover every relevant core event. The
current theorem does not itself construct that representative family.

`EnumeratedCores.representative-tail-bound` accepts any finite list whose
bad-core events cover those of the original tuples. It bounds the tail using
the sum over that list, so a proved duplicate-free cover can improve the
bound. The coverage hypothesis is explicit; merely removing tuples without
proving coverage is insufficient.
`support-representative-tail-bound` derives that coverage when each original
core has a listed representative with the same containment event. For
hypergraph edges, equal support unions imply this hypothesis; selecting and
counting those unions is a separate finite-combinatorial construction.

When equivalence of containment events is decidable,
`EnumeratedCores.Deduplicated.representatives` applies list deduplication to
the tuples. `select` proves that every tuple has a representative with the
same containment event; `no-longer` bounds the representative-list length by
the original length. `deduplicated-tail-bound` uses those representatives in
the moment bound. Deciding equality of support unions supplies the
hypothesis for a finite hypergraph.
A decidable relation may also be used when it only implies containment-event
equality. `deduplicated-by-tail-bound` needs no completeness or equivalence
laws for this relation; its soundness suffices for the coverage proof.

`HypergraphCores` instantiates this construction for finite vertex sets.
It stores each tuple's support union as a Boolean vector, decides equality of
these vectors and proves that equal supports give equal containment events.
Its one-vertex example has two edge labels with the same support: among the
empty tuple and the two one-edge tuples, only two support descriptions remain.
`Core.Bound.distinct-supports` proves pairwise distinctness of the retained
unions, and `support-vectors-distinct` transfers it to their Boolean vectors.

`Core.Bound.support-count` bounds the number of retained unions by `2^n`
for `n` vertices. It applies the general finite-setoid result
`FiniteCardinality.Bound.unique-size` to the distinct support vectors.
The bound holds for every edge family; smaller bounds can use edge sizes.
`support-filter-count` improves this when every retained union satisfies a
Boolean property: its bound counts only the support vectors with that
property. It derives from the general finite-setoid theorem
`FiniteCardinality.Bound.unique-filter-size`.
If each edge in a tuple has at most `d` vertices,
`HypergraphCores.Core.union-weight-bound` bounds its support union by
`length tuple · d`. It reuses the union/intersection identity exposed as
`JointInclusion.weight-union-intersection`.
`Core.Bound.support-bounded-count` combines these results: when every edge
has at most `d` vertices, it bounds the number of retained unions by the
number of Boolean vectors of weight at most `L · d`. The one-vertex example
checks a bound of two. `WeightShells.vector-bounded-count` proves that this
count is `Σ_{j≤L·d} C(n,j)`, giving `Core.Bound.support-binomial-bound`.

`Core.Bound.binomial-tail-bound` uses this count in the high-moment tail
bound when every bad-core event has unnormalized mass at most `c`. Its
first term is `T^L · (Σ_{j≤L·d} C(n,j)) · c`; the second is the existing
seed-free moment term. The theorem assumes the mass bound explicitly and
does not assume independence.
`short-binomial-tail-bound` uses a moment of order `L + 1` while retaining
the same cores of length at most `L`; it shares the bad-core sum estimate
with the order-`L` theorem.
