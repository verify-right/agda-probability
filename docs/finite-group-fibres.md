# Finite group homomorphisms

Let `f : G → H` preserve multiplication, where both groups are finite.
Translation by `a` bijects the kernel of `f` with the fibre over `f(a)`:
`f(xa) = f(x)f(a)` equals `f(a)` exactly when `f(x)` is the identity.
`Probability.FiniteGroupHomomorphism.Hom.fibre-image` proves the resulting
cardinality equality using finite setoid enumeration. This is the fibre
argument behind the [first isomorphism theorem](https://encyclopediaofmath.org/wiki/Homomorphism_theorem).

If `f` is surjective, `fibre-surjective` proves every fibre has kernel size,
and `uniform-pushforward` applies `Probability.Finite.Map.uniform`. Thus the
pushforward of a uniform input is uniform on the codomain. A finite linear
map is a homomorphism of its additive groups; surjectivity must still be
proved for the particular map. These statements also hold for noncommutative
groups and do not assert any cryptographic security property.
