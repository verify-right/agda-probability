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
open import Data.Vec.Functional.Relation.Binary.Pointwise.Properties using (foldr-cong)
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
  sum-mono = foldr-cong {S = _≤_} +-mono ≤-refl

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

  -- An average is at most any pointwise upper bound: if w is a probability
  -- law and f ≤ M everywhere, then E_w[f] ≤ M. With w the law of the shell
  -- (weight) of a noise vector and f(ŵ) the failure probability given the
  -- shell ŵ, this bounds the failure probability by max over the support
  -- of the shell law; it needs no monotonicity in ŵ.
  E-upper : ∀ {n} {w : Weights n} {f} (M : Carrier) → Nonneg w → total w ≈ 1# → (∀ i → f i ≤ M) → E w f ≤ M
  E-upper {w = w} M nn normalized f≤M = ≤-trans (E-mono nn f≤M)
    (≤-reflexive (trans (E-cong {w = w} (λ _ → refl) (λ _ → sym (*-identityʳ M)))
      (trans (E-scale w M (λ _ → 1#)) (trans (*-congˡ normalized) (*-identityʳ M)))))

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

  -- Multiplicative domination: if w ≤ τ·v pointwise, then E_w[f] ≤ τ·E_v[f]
  -- for every f ≥ 0. With f an indicator, Pr_w[A] ≤ τ·Pr_v[A]: a bound
  -- proved under v transfers to w at a factor τ, with no additive loss.
  dominated : ∀ {n} {w v : Weights n} (τ : Carrier) → (∀ i → w i ≤ τ * v i) →
    ∀ f → (∀ i → 0# ≤ f i) → E w f ≤ τ * E v f
  dominated {n} {w} {v} τ wτv f f≥0 = ≤-trans (sum-mono point) (≤-reflexive (E-weights v τ f))
    where
    point : ∀ i → w i * f i ≤ (τ * v i) * f i
    point i = ≤-trans (≤-reflexive (*-comm (w i) (f i)))
      (≤-trans (*-mono-nonneg (f≥0 i) (wτv i)) (≤-reflexive (*-comm (f i) (τ * v i))))

  dominated-Pr : ∀ {n} {w v : Weights n} (τ : Carrier) → (∀ i → w i ≤ τ * v i) →
    ∀ A → Pr w A ≤ τ * Pr v A
  dominated-Pr τ wτv A = dominated τ wτv (λ i → indicator (A i)) (λ i → indicator-nonneg (A i))

  -- The lower bound: σ·v ≤ w gives σ·E_v[f] ≤ E_w[f] for f ≥ 0.
  dominating : ∀ {n} {w v : Weights n} (σ : Carrier) → (∀ i → σ * v i ≤ w i) →
    ∀ f → (∀ i → 0# ≤ f i) → σ * E v f ≤ E w f
  dominating {n} {w} {v} σ σvw f f≥0 = ≤-trans (≤-reflexive (sym (E-weights v σ f))) (sum-mono point)
    where
    point : ∀ i → (σ * v i) * f i ≤ w i * f i
    point i = ≤-trans (≤-reflexive (*-comm (σ * v i) (f i)))
      (≤-trans (*-mono-nonneg (f≥0 i) (σvw i)) (≤-reflexive (*-comm (f i) (w i))))

  dominating-Pr : ∀ {n} {w v : Weights n} (σ : Carrier) → (∀ i → σ * v i ≤ w i) →
    ∀ A → σ * Pr v A ≤ Pr w A
  dominating-Pr σ σvw A = dominating σ σvw (λ i → indicator (A i)) (λ i → indicator-nonneg (A i))

  -- Domination is preserved by any nonnegative kernel, in particular by
  -- pushing forward along a function (`deterministic`).
  dominated-bind : ∀ {n m} {w v : Weights n} (τ : Carrier) → (∀ i → w i ≤ τ * v i) →
    (K : Matrix n m) → (∀ i j → 0# ≤ K i j) → ∀ j → (w >>= K) j ≤ τ * (v >>= K) j
  dominated-bind τ wτv K K≥0 j = dominated τ wτv (λ i → K i j) (λ i → K≥0 i j)

  -- Factors multiply: 0 ≤ x ≤ τ·y and 0 ≤ x′ ≤ τ′·y′ give x·x′ ≤ (τ·τ′)·(y·y′).
  dominated-* : ∀ {x y x′ y′} (τ τ′ : Carrier) → 0# ≤ x → 0# ≤ x′ → x ≤ τ * y → x′ ≤ τ′ * y′ →
    x * x′ ≤ (τ * τ′) * (y * y′)
  dominated-* {x} {y} {x′} {y′} τ τ′ x≥0 x′≥0 xy x′y′ =
    ≤-trans (≤-trans (≤-reflexive (*-comm x x′)) (*-mono-nonneg x′≥0 xy))
      (≤-trans (≤-reflexive (*-comm x′ (τ * y)))
        (≤-trans (*-mono-nonneg (≤-trans x≥0 xy) x′y′) (≤-reflexive (swap τ y τ′ y′))))
    where
    swap : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
    swap a b c d = trans (*-assoc a b (c * d)) (trans (*-cong refl (trans (sym (*-assoc b c d)) (trans (*-cong (*-comm b c) refl) (*-assoc c b d))))
      (sym (*-assoc a c (b * d))))

  -- Sequential sampling: if w ≤ τ·v and every row K i ≤ σ·L i, the joint
  -- weights satisfy w ⋉ K ≤ (τ·σ)·(v ⋉ L).
  dominated-⋉ : ∀ {n m} {w v : Weights n} {K L : Matrix n m} (τ σ : Carrier) → Nonneg w → (∀ i j → 0# ≤ K i j) →
    (∀ i → w i ≤ τ * v i) → (∀ i j → K i j ≤ σ * L i j) → ∀ i j → (w ⋉ K) i j ≤ (τ * σ) * (v ⋉ L) i j
  dominated-⋉ τ σ nn K≥0 wτv KσL i j = dominated-* τ σ (nn i) (K≥0 i j) (wτv i) (KσL i j)

  -- Independent products: the constant-kernel case of ⋉.
  dominated-⊗ : ∀ {n m} {w v : Weights n} {w′ v′ : Weights m} (τ τ′ : Carrier) → Nonneg w → Nonneg w′ →
    (∀ i → w i ≤ τ * v i) → (∀ j → w′ j ≤ τ′ * v′ j) → ∀ i j → (w ⊗ w′) i j ≤ (τ * τ′) * (v ⊗ v′) i j
  dominated-⊗ τ τ′ nn nn′ wτv w′τv′ = dominated-⋉ τ τ′ nn (λ _ j → nn′ j) wτv (λ _ j → w′τv′ j)

  -- Composition of kernels: if K ≤ σ·L and K′ ≤ σ′·L′ entrywise (K, K′ ≥ 0)
  -- then K·K′ ≤ (σ·σ′)·(L·L′). Iterating covers adaptive sampling over
  -- several rounds, each round's kernel depending on the current state.
  dominated-· : ∀ {m k n} {K L : Matrix m k} {K′ L′ : Matrix k n} (σ σ′ : Carrier) →
    (∀ i l → 0# ≤ K i l) → (∀ l j → 0# ≤ K′ l j) → (∀ i l → K i l ≤ σ * L i l) → (∀ l j → K′ l j ≤ σ′ * L′ l j) →
    ∀ i j → (K · K′) i j ≤ (σ * σ′) * (L · L′) i j
  dominated-· {k = k} {L = L} {L′ = L′} σ σ′ K≥0 K′≥0 KL K′L′ i j =
    ≤-trans (sum-mono (λ l → dominated-* σ σ′ (K≥0 i l) (K′≥0 l j) (KL i l) (K′L′ l j)))
      (≤-reflexive (sym (*-distribˡ-sum {k} (σ * σ′) (λ l → L i l * L′ l j))))

  -- Sequential bind with different kernels on both sides.
  dominated-bind-kernel : ∀ {n m} {w v : Weights n} {K L : Matrix n m} (τ σ : Carrier) → Nonneg w → (∀ i j → 0# ≤ K i j) →
    (∀ i → w i ≤ τ * v i) → (∀ i j → K i j ≤ σ * L i j) → ∀ j → (w >>= K) j ≤ (τ * σ) * (v >>= L) j
  dominated-bind-kernel {w = w} {v} {K} {L} τ σ nn K≥0 wτv KσL j = dominated-· {K = row w} {L = row v} {K′ = K} {L′ = L} τ σ (λ _ l → nn l) K≥0 (λ _ l → wτv l) KσL Data.Fin.Base.zero j
    where import Data.Fin.Base
