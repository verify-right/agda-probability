{-# OPTIONS --safe --without-K #-}
-- The number of failures among independent trials.
--
-- Trial i succeeds with weight sᵢ and fails with weight fᵢ (probabilities
-- when sᵢ + fᵢ = 1). For independent trials, `exactly os j` is the weight of
-- exactly j failures and `atMost os t` of at most t. Both are coefficients
-- of the generating function Πᵢ (sᵢ + u·fᵢ), computed one trial at a time:
--   exactly ((s, f) ∷ os) (j + 1) = s·exactly os (j + 1) + f·exactly os j.
-- With probabilities sᵢ + fᵢ = 1 this is the Poisson binomial law.
--
-- `atMost-improve`: moving weight d ≥ 0 from failure to success in any
-- trial, (s, f + d) ↦ (s + d, f), does not decrease `atMost os t`. So lower
-- bounds on success probabilities, with the complementary failure
-- probabilities, give a lower bound on Pr[at most t failures]. Only an
-- ordered commutative semiring is needed: no subtraction, no coupling.
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.FailureCount {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Probability.Order R using (Ordered; module Properties)
import Relation.Binary.Reasoning.Setoid as Reasoning
open import Level using (_⊔_)

-- (success weight, failure weight).
Outcome : Set c
Outcome = Carrier × Carrier

exactly : List Outcome → ℕ → Carrier
exactly [] zero = 1#
exactly [] (suc j) = 0#
exactly ((s , f) ∷ os) zero = s * exactly os zero
exactly ((s , f) ∷ os) (suc j) = s * exactly os (suc j) + f * exactly os j

atMost : List Outcome → ℕ → Carrier
atMost os zero = exactly os zero
atMost os (suc t) = atMost os t + exactly os (suc t)

-- atMost satisfies the same recursion as exactly.
atMost-cons : ∀ s f os t → atMost ((s , f) ∷ os) (suc t) ≈ s * atMost os (suc t) + f * atMost os t
atMost-cons s f os zero = begin
  s * exactly os 0 + (s * exactly os 1 + f * exactly os 0) ≈⟨ sym (+-assoc _ _ _) ⟩
  s * exactly os 0 + s * exactly os 1 + f * exactly os 0   ≈⟨ +-congʳ (sym (distribˡ s _ _)) ⟩
  s * (exactly os 0 + exactly os 1) + f * exactly os 0     ∎
  where open Reasoning setoid
atMost-cons s f os (suc t) = begin
  atMost ((s , f) ∷ os) (suc t) + (s * exactly os (suc (suc t)) + f * exactly os (suc t))
    ≈⟨ +-congʳ (atMost-cons s f os t) ⟩
  (s * atMost os (suc t) + f * atMost os t) + (s * exactly os (suc (suc t)) + f * exactly os (suc t))
    ≈⟨ swap _ _ _ _ ⟩
  (s * atMost os (suc t) + s * exactly os (suc (suc t))) + (f * atMost os t + f * exactly os (suc t))
    ≈⟨ +-cong (sym (distribˡ s _ _)) (sym (distribˡ f _ _)) ⟩
  s * atMost os (suc (suc t)) + f * atMost os (suc t) ∎
  where
  open Reasoning setoid
  -- (a + b) + (c + d) ≈ (a + c) + (b + d).
  swap : ∀ a b c d → (a + b) + (c + d) ≈ (a + c) + (b + d)
  swap a b c d = begin
    (a + b) + (c + d) ≈⟨ +-assoc a b (c + d) ⟩
    a + (b + (c + d)) ≈⟨ +-congˡ (sym (+-assoc b c d)) ⟩
    a + ((b + c) + d) ≈⟨ +-congˡ (+-congʳ (+-comm b c)) ⟩
    a + ((c + b) + d) ≈⟨ +-congˡ (+-assoc c b d) ⟩
    a + (c + (b + d)) ≈⟨ sym (+-assoc a c (b + d)) ⟩
    (a + c) + (b + d) ∎

module Bounds {ℓ′} (O : Ordered ℓ′) where
  open Ordered O
  open Properties O

  nonneg-* : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x * y
  nonneg-* {x} x≥0 y≥0 = ≤-trans (≤-reflexive (sym (zeroʳ x))) (*-mono-nonneg x≥0 y≥0)

  nonneg-+ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ x + y
  nonneg-+ x≥0 y≥0 = ≤-trans (≤-reflexive (sym (+-identityʳ 0#))) (+-mono x≥0 y≥0)

  Nonnegative : List Outcome → Set ℓ′
  Nonnegative [] = Data.Unit.Polymorphic.⊤
    where import Data.Unit.Polymorphic
  Nonnegative ((s , f) ∷ os) = (0# ≤ s) × (0# ≤ f) × Nonnegative os

  exactly-nonneg : ∀ os → Nonnegative os → ∀ j → 0# ≤ exactly os j
  exactly-nonneg [] _ zero = 0≤1
  exactly-nonneg [] _ (suc j) = ≤-refl
  exactly-nonneg ((s , f) ∷ os) (s≥0 , f≥0 , nn) zero = nonneg-* s≥0 (exactly-nonneg os nn zero)
  exactly-nonneg ((s , f) ∷ os) (s≥0 , f≥0 , nn) (suc j) =
    nonneg-+ (nonneg-* s≥0 (exactly-nonneg os nn (suc j))) (nonneg-* f≥0 (exactly-nonneg os nn j))

  -- atMost is increasing in t.
  atMost-step : ∀ os → Nonnegative os → ∀ t → atMost os t ≤ atMost os (suc t)
  atMost-step os nn t = ≤-trans (≤-reflexive (sym (+-identityʳ _))) (+-mono ≤-refl (exactly-nonneg os nn (suc t)))

  atMost-nonneg : ∀ os → Nonnegative os → ∀ t → 0# ≤ atMost os t
  atMost-nonneg os nn zero = exactly-nonneg os nn zero
  atMost-nonneg os nn (suc t) = ≤-trans (atMost-nonneg os nn t) (atMost-step os nn t)

  -- One trial improved: (s, f + d) ↦ (s + d, f).
  data Improves : List Outcome → List Outcome → Set (c ⊔ ℓ ⊔ ℓ′) where
    []  : Improves [] []
    _∷_ : ∀ {s f d os os′} → 0# ≤ d → Improves os os′ → Improves ((s , f + d) ∷ os) ((s + d , f) ∷ os′)

  private
    head-improve : ∀ {s f d a b} → 0# ≤ d → a ≤ b → s * b + (f + d) * a ≤ (s + d) * b + f * a
    head-improve {s} {f} {d} {a} {b} d≥0 a≤b = ≤-trans (≤-reflexive lhs) (≤-trans (+-mono ≤-refl (*-mono-nonneg d≥0 a≤b)) (≤-reflexive rhs))
      where
      lhs : s * b + (f + d) * a ≈ (s * b + f * a) + d * a
      lhs = trans (+-congˡ (distribʳ a f d)) (sym (+-assoc _ _ _))
      rhs : (s * b + f * a) + d * b ≈ (s + d) * b + f * a
      rhs = trans (+-assoc _ _ _) (trans (+-congˡ (+-comm _ _)) (trans (sym (+-assoc _ _ _)) (+-congʳ (sym (distribʳ b s d)))))

  -- Improving trials does not decrease Pr[at most t failures].
  atMost-improve : ∀ {os os′} → Improves os os′ → Nonnegative os → Nonnegative os′ → ∀ t → atMost os t ≤ atMost os′ t
  atMost-improve [] _ _ t = ≤-refl
  atMost-improve {(s , _) ∷ os} {(_ , f) ∷ os′} (_∷_ {d = d} d≥0 imp) (s≥0 , _ , nn) (_ , f≥0 , nn′) zero =
    ≤-trans (*-mono-nonneg s≥0 (atMost-improve imp nn nn′ zero))
      (≤-trans (≤-reflexive (sym (+-identityʳ _)))
        (≤-trans (+-mono ≤-refl (nonneg-* d≥0 (atMost-nonneg os′ nn′ zero))) (≤-reflexive (sym (distribʳ _ s d)))))
  atMost-improve {(s , _) ∷ os} {(_ , f) ∷ os′} (_∷_ {d = d} d≥0 imp) (s≥0 , fd≥0 , nn) (sd≥0 , f≥0 , nn′) (suc t) =
    ≤-trans (≤-reflexive (atMost-cons s _ os t))
    (≤-trans (+-mono (*-mono-nonneg s≥0 (atMost-improve imp nn nn′ (suc t))) (*-mono-nonneg fd≥0 (atMost-improve imp nn nn′ t)))
    (≤-trans (head-improve d≥0 (atMost-step os′ nn′ t))
    (≤-reflexive (sym (atMost-cons _ f os′ t)))))
