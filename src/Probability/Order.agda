{-# OPTIONS --safe --without-K #-}
-- Order properties of expectations with nonnegative weights: monotonicity,
-- union bounds without independence assumptions, and Markov's inequality
-- in the multiplicative form c·Pr[f ≥ c] ≤ E[f], which needs no division.
-- The order is any preorder compatible with + and with multiplication by
-- nonnegative elements; ℕ and ℚ are instances.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (Level; _⊔_)
module Probability.Order {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Probability.Weights R

record Ordered ℓ′ : Set (c ⊔ ℓ ⊔ Level.suc ℓ′) where
  infix 4 _≤_
  field
    _≤_ : Carrier → Carrier → Set ℓ′
    ≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y
    ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    +-mono : ∀ {x y u v} → x ≤ y → u ≤ v → x + u ≤ y + v
    *-mono-nonneg : ∀ {w x y} → 0# ≤ w → x ≤ y → w * x ≤ w * y
    0≤1 : 0# ≤ 1#

module Properties {ℓ′} (O : Ordered ℓ′) where
  open Ordered O

  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl = ≤-reflexive refl

  Nonneg : ∀ {n} → Weights n → Set ℓ′
  Nonneg w = ∀ i → 0# ≤ w i

  sum-mono : ∀ {n} {f g : Fin n → Carrier} → (∀ i → f i ≤ g i) → sum f ≤ sum g
  sum-mono {ℕ.zero} h = ≤-refl
  sum-mono {ℕ.suc n} h = +-mono (h zero) (sum-mono (λ i → h (suc i)))

  -- Monotonicity of expectation.
  E-mono : ∀ {n} {w : Weights n} {f g} → Nonneg w → (∀ i → f i ≤ g i) → E w f ≤ E w g
  E-mono nn h = sum-mono (λ i → *-mono-nonneg (nn i) (h i))

  E-nonneg : ∀ {n} {w : Weights n} {f} → Nonneg w → (∀ i → 0# ≤ f i) → 0# ≤ E w f
  E-nonneg {n} {w} nn h = ≤-trans (≤-reflexive (sym (trans (sum-cong-≋ {n} (λ i → zeroʳ (w i))) (sum-zero n))))
    (E-mono nn h)

  -- Inclusion of events: if f implies g pointwise then Pr[f] ≤ Pr[g].
  indicator-mono : ∀ {a b} → (a ≡ true → b ≡ true) → indicator a ≤ indicator b
  indicator-mono {false} {false} h = ≤-refl
  indicator-mono {false} {true} h = 0≤1
  indicator-mono {true} {true} h = ≤-refl
  indicator-mono {true} {false} h with h E.refl
  ... | ()

  Pr-mono : ∀ {n} {w : Weights n} {f g : Fin n → Bool} → Nonneg w → (∀ i → f i ≡ true → g i ≡ true) → Pr w f ≤ Pr w g
  Pr-mono nn h = E-mono nn (λ i → indicator-mono (h i))

  indicator-nonneg : ∀ a → 0# ≤ indicator a
  indicator-nonneg true = 0≤1
  indicator-nonneg false = ≤-refl

  -- Pr[f ∨ g] ≤ Pr[f] + Pr[g], with no independence assumption.
  indicator-∨ : ∀ a b → indicator (a ∨ b) ≤ indicator a + indicator b
  indicator-∨ false b = ≤-reflexive (sym (+-identityˡ _))
  indicator-∨ true b = ≤-trans (≤-reflexive (sym (+-identityʳ 1#))) (+-mono ≤-refl (indicator-nonneg b))

  union-bound : ∀ {n} {w : Weights n} (f g : Fin n → Bool) → Nonneg w → Pr w (λ i → f i ∨ g i) ≤ Pr w f + Pr w g
  union-bound {w = w} f g nn = ≤-trans (E-mono nn (λ i → indicator-∨ (f i) (g i)))
    (≤-reflexive (E-+ w (λ i → indicator (f i)) (λ i → indicator (g i))))

  -- Pr[∃k. Aₖ] ≤ Σₖ Pr[Aₖ] for finitely many events.
  any : ∀ {K} → (Fin K → Bool) → Bool
  any {ℕ.zero} a = false
  any {ℕ.suc K} a = a zero ∨ any (λ k → a (suc k))

  union-bound-many : ∀ {K n} {w : Weights n} (A : Fin K → Fin n → Bool) → Nonneg w →
    Pr w (λ i → any (λ k → A k i)) ≤ sum (λ k → Pr w (A k))
  union-bound-many {ℕ.zero} {n} {w} A nn = ≤-reflexive (trans (sum-cong-≋ {n} (λ i → zeroʳ (w i))) (sum-zero n))
  union-bound-many {ℕ.suc K} A nn = ≤-trans (union-bound (A zero) (λ i → any (λ k → A (suc k) i)) nn)
    (+-mono ≤-refl (union-bound-many (λ k → A (suc k)) nn))

  -- Markov: if f ≥ 0 and f ≥ c on the event, then c·Pr[event] ≤ E[f].
  markov : ∀ {n} {w : Weights n} (f : Fin n → Carrier) (event : Fin n → Bool) (a : Carrier) → Nonneg w →
    (∀ i → 0# ≤ f i) → (∀ i → event i ≡ true → a ≤ f i) → a * Pr w event ≤ E w f
  markov {w = w} f event a nn f≥0 large = ≤-trans (≤-reflexive (sym (E-scale w a (λ i → indicator (event i)))))
    (E-mono nn point)
    where
    point : ∀ i → a * indicator (event i) ≤ f i
    point i with event i in eq
    ... | true = ≤-trans (≤-reflexive (*-identityʳ a)) (large i eq)
    ... | false = ≤-trans (≤-reflexive (zeroʳ a)) (f≥0 i)
