# Independent keys and shared coins

Suppose a randomized experiment chooses a coin outcome `r`, then tests two
independent keys against that same outcome. If one of two equally weighted
keys fails for each of two equally weighted coin outcomes, the number of
failing keys is one for either outcome. Its unnormalized second moment is
`1² + 1² = 2`.

For key weights `w`, coin weights `v`, and a Boolean failure predicate, put

```text
F(r) = Σₖ w(k) [failure(k, r)].
```

Expanding the `s`th power chooses an ordered `s`-tuple of keys. Each tuple
has product weight, but every failure predicate sees the **same** `r`:

```text
Σᵣ v(r) F(r)ˢ = Σₖ₁,…,ₖₛ Σᵣ v(r) Πⱼ w(kⱼ)[failure(kⱼ, r)].
```

[SharedCoins.shared-key-moment](../src/Probability/SharedCoins.agda) proves
this for finite lists and natural weights. It reuses the ordered-tuple power
expansion and finite sum interchange. Repetitions in a list represent repeated
weighted outcomes; independence refers to forming the product of key weights.
The executable example checks the two-key calculation. For the related
cryptanalytic setting, see [*Failing Gracefully*](https://eprint.iacr.org/2022/365).

For normalized probability laws, divide both sides by the coin mass times
the `s`th power of the key mass, provided both masses are positive. This
identity alone gives no bound on a cryptographic failure probability or its
moments. In particular, replacing the shared coin by independent coins would
change the joint experiment and needs a separate argument.

**Exercise.** Let key `0` fail on both coin outcomes and key `1` never fail.
Compute `F(r)` and the unnormalized second moment. Now compare the joint
failure counts for key tuples `(0,0)` and `(0,1)`.
