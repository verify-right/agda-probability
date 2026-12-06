# Bounding a family by pairwise intersections

Take the three two-element subsets of `{0,1,2}`. Each contains two points,
and any two meet in one point. Can a fourth subset have those same properties?

Write `L` for the number of sets, `n` for the number of points, `a` for the
size of each set, and `q` for an upper bound on the intersection of two
distinct sets. Count incidences between points and sets. If `d(x)` is the
number of sets containing point `x`, then `Σₓ d(x) = La` and

```text
Σₓ d(x)² ≤ La + L(L − 1)q.
```

The diagonal terms count individual incidences. The ordered off-diagonal
terms count intersections of distinct sets. Cauchy–Schwarz gives
`(La)² ≤ n Σₓ d(x)²`. For a nonempty family, cancel `L` to obtain

```text
L a² ≤ n(a + (L − 1)q).
```

If `q ≤ a` and `nq ≤ a²`, this can be written without division as

```text
L(a² − nq) ≤ n(a − q).
```

For the three two-element subsets, `n = 3`, `a = 2`, and `q = 1`, so the
last inequality says `L ≤ 3`. The family above attains equality.

[IncidenceBound.agda](../src/Probability/IncidenceBound.agda) proves the
first bound as `incidence-bound`, its exact-column form as
`exact-column-bound`, and the subtracted form as `list-size-bound`. It reuses
finite Cauchy–Schwarz and the incidence moment identities in `WordMoments`.
The triangle example checks equality. A list-decoding application must still
show that distinct candidate words have the claimed pairwise agreement bound;
[IncidenceSelection.agda](../src/Probability/IncidenceSelection.agda)
constructively chooses `a` incidences per candidate when each has at least
`a`, and proves the same bound. The inequality alone is not a decoder or a
soundness proof.
See Haböck, [*A summary on the FRI low degree test*, Appendix A](https://eprint.iacr.org/2022/1216).

**Exercise.** Apply the unnormalized inequality with `n = 7`, `a = 3`, and
`q = 1`. What upper bound on `L` follows? What changes if `a² ≤ nq`?
