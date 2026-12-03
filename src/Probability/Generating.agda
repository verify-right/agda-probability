{-# OPTIONS --safe --without-K #-}
-- Probability generating functions of ℕ-valued statistics,
--   G_X(t) = E[t^X],
-- with the product rule for independent sums and the exponential Markov
-- (Chernoff) bound t^a·Pr[X ≥ a] ≤ G_X(t) for t ≥ 1. Both use only a
-- commutative semiring (and, for the bound, an order), so they hold over
-- ℕ and ℚ and need no exponential function or division.
--
-- See Feller, An Introduction to Probability Theory and Its Applications,
-- Vol. I, 3rd ed., 1968, Ch. XI (generating functions); the bound is the
-- Chernoff bound (Chernoff, Ann. Math. Statist. 23(4), 1952,
-- https://doi.org/10.1214/aoms/1177729330) at a fixed base t.
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.Generating {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s; _≤ᵇ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (T)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Algebra.Properties.Semiring.Exp semiring public using (_^_)
open import Algebra.Properties.Semiring.Exp semiring using (^-homo-*)
open import Probability.Weights R
open import Probability.Joint R using (E₂-⊗-product)
open import Probability.Order R using (Ordered; module Properties)

-- G_X(t) = E_w[t^X].
pgf : ∀ {n} → Weights n → (Fin n → ℕ) → Carrier → Carrier
pgf w X t = E w (λ i → t ^ X i)

-- For independent X and Y, G_{X+Y} = G_X·G_Y.
pgf-⊗ : ∀ {n m} (w : Weights n) (v : Weights m) (X : Fin n → ℕ) (Y : Fin m → ℕ) t →
  E₂ (w ⊗ v) (λ i j → t ^ (X i ℕ.+ Y j)) ≈ pgf w X t * pgf v Y t
pgf-⊗ {n} {m} w v X Y t = trans
  (sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → *-cong refl (^-homo-* t (X i) (Y j)))))
  (E₂-⊗-product w v (λ i → t ^ X i) (λ j → t ^ Y j))

module Bounds {ℓ′} (O : Ordered ℓ′) where
  open Ordered O
  open Properties O

  private
    0≤t : ∀ {t} → 1# ≤ t → 0# ≤ t
    0≤t 1≤t = ≤-trans 0≤1 1≤t

  ^-nonneg : ∀ {t} → 0# ≤ t → ∀ a → 0# ≤ t ^ a
  ^-nonneg t≥0 ℕ.zero = 0≤1
  ^-nonneg {t} t≥0 (ℕ.suc a) = ≤-trans (≤-reflexive (sym (zeroʳ t))) (*-mono-nonneg t≥0 (^-nonneg t≥0 a))

  -- For t ≥ 1, a ↦ t^a is increasing.
  ^-mono : ∀ {t} → 1# ≤ t → ∀ {a b} → a ℕ.≤ b → t ^ a ≤ t ^ b
  ^-mono {t} t≥1 {b = ℕ.zero} z≤n = ≤-refl
  ^-mono {t} t≥1 {b = ℕ.suc b} z≤n = ≤-trans t≥1 (≤-trans (≤-reflexive (sym (*-identityʳ t)))
    (*-mono-nonneg (0≤t t≥1) (^-mono t≥1 {b = b} z≤n)))
  ^-mono {t} t≥1 (s≤s a≤b) = *-mono-nonneg (0≤t t≥1) (^-mono t≥1 a≤b)

  -- Chernoff at base t: t^a·Pr[X ≥ a] ≤ E[t^X].
  chernoff : ∀ {n} {w : Weights n} (X : Fin n → ℕ) {t} → 1# ≤ t → ∀ a → Nonneg w →
    t ^ a * Pr w (λ i → a ≤ᵇ X i) ≤ pgf w X t
  chernoff X {t} t≥1 a nn = markov (λ i → t ^ X i) (λ i → a ≤ᵇ X i) (t ^ a) nn
    (λ i → ^-nonneg (0≤t t≥1) (X i))
    (λ i large → ^-mono t≥1 (NP.≤ᵇ⇒≤ a (X i) (E.subst T (E.sym large) _)))
