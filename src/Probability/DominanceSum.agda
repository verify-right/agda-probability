{-# OPTIONS --safe --without-K #-}
-- Stochastic dominance is preserved by sums of independent coordinates.
--
-- States are natural numbers ordered by ≤. If each coordinate law p′ᵢ
-- dominates pᵢ, then for independent coordinates and every threshold c
-- (`tail`):
--   Pr_p[c ≤ X₁ + ⋯ + X_k] ≤ Pr_p′[c ≤ X₁′ + ⋯ + X_k′]
-- (unnormalized weights, as in `Probability.Dominance`). The tail
-- indicator of the sum is monotone in each coordinate, so this is an
-- instance of `Coordinates.hybrid`. Shaked and Shanthikumar, Stochastic
-- Orders (2007), Thm. 1.A.3(b). Use: total-error counts (e.g. the
-- concatenated GMD cost Σ eᵢ) under dominating per-block laws.
module Probability.DominanceSum where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _≤ᵇ_)
import Data.Nat.Base
import Data.Bool.Base
import Data.Unit.Base
import Data.Nat.Properties as NP
open import Data.Bool.Base using (if_then_else_; true; false)
open import Data.List.Base using (List)
open import Data.Vec.Base using (Vec; []; _∷_; _[_]≔_; sum)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Dominance (λ (x y : ℕ) → x ≤ y) using (Dominated; module Coordinates)

-- Replacing a coordinate by a larger value increases the sum.
sum-update : ∀ {k} i (v : Vec ℕ k) {x y} → x ≤ y → sum (v [ i ]≔ x) ≤ sum (v [ i ]≔ y)
sum-update zero (a ∷ v) le = NP.+-monoˡ-≤ (sum v) le
sum-update (suc i) (a ∷ v) le = NP.+-monoʳ-≤ a (sum-update i v le)

private
  subst-T : ∀ {b} → b ≡ true → Data.Bool.Base.T b
  subst-T refl = Data.Unit.Base.tt

-- [c ≤ s] as 0/1.
over : ℕ → ℕ → ℕ
over c s = if c ≤ᵇ s then 1 else 0

over-mono : ∀ c {s t} → s ≤ t → over c s ≤ over c t
over-mono c {s} {t} le with c ≤ᵇ s in cs
... | false = Data.Nat.Base.z≤n
... | true with c ≤ᵇ t | NP.≤⇒≤ᵇ {c} {t} (NP.≤-trans (NP.≤ᵇ⇒≤ c s (subst-T cs)) le)
...   | true | _ = NP.≤-refl

module _ (xs : List ℕ) where
  open Coordinates xs

  tail : ∀ {k} (p p′ : Fin k → ℕ → ℕ) → (∀ i → Dominated xs (p i) (p′ i)) → ∀ c →
    E⃗ p (λ v → over c (sum v)) ≤ E⃗ p′ (λ v → over c (sum v))
  tail p p′ d c = hybrid p p′ d (λ v → over c (sum v))
    (coordinatewise (λ v → over c (sum v)) (λ i v le → over-mono c (sum-update i v le)))
