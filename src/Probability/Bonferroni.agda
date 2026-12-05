{-# OPTIONS --safe --without-K #-}
-- Second Bonferroni inequality for an arbitrary finite law:
--   Σ_i μ(A_i) ≤ μ(∪_i A_i) + Σ_{i<j} μ(A_i ∩ A_j)            (`bonferroni`),
-- i.e. μ(∪ A_i) ≥ Σ μ(A_i) − Σ_{i<j} μ(A_i ∩ A_j), stated without
-- subtraction. Pointwise: if k events hold then k ≤ [k ≥ 1] + C(k, 2)
-- (`pointwise`). Used for planted-configuration lower bounds such as
-- K·q_m − C(K, 2)·q_(2m) for K disjoint intervals.
module Probability.Bonferroni where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Probability.FixedWeight using (total; total-cong; total-+)
open import Probability.ListTotals using (total-scale)
open import Probability.Finite using (total-mono)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

bit : Bool → ℕ
bit false = 0
bit true = 1

module _ {Ω : Set} where

  -- Number of events holding at ω, union indicator, and ordered pair count.
  hits : List (Ω → Bool) → Ω → ℕ
  hits [] ω = 0
  hits (A ∷ As) ω = bit (A ω) + hits As ω

  any : List (Ω → Bool) → Ω → Bool
  any [] ω = false
  any (A ∷ As) ω = A ω ∨ any As ω

  pairs : List (Ω → Bool) → Ω → ℕ
  pairs [] ω = 0
  pairs (A ∷ As) ω = bit (A ω) * hits As ω + pairs As ω

  pointwise : ∀ As ω → hits As ω ≤ bit (any As ω) + pairs As ω
  pointwise [] ω = z≤n
  pointwise (A ∷ As) ω with A ω
  ... | false = pointwise As ω
  ... | true = s≤s (N.≤-trans (N.≤-reflexive (sym′ (N.+-identityʳ (hits As ω)))) (N.m≤m+n (hits As ω + 0) (pairs As ω)))
    where sym′ = Relation.Binary.PropositionalEquality.sym
          import Relation.Binary.PropositionalEquality

  module _ (outcomes : List Ω) (μ : Ω → ℕ) where

    mass : (Ω → ℕ) → ℕ
    mass g = total (λ ω → μ ω * g ω) outcomes

    -- Σ_i μ(A_i) and Σ_{i<j} μ(A_i ∩ A_j), event by event.
    singles : List (Ω → Bool) → ℕ
    singles [] = 0
    singles (A ∷ As) = mass (λ ω → bit (A ω)) + singles As

    doubles : List (Ω → Bool) → ℕ
    doubles [] = 0
    doubles (A ∷ As) = mass (λ ω → bit (A ω) * hits As ω) + doubles As

    private
      mass-+ : ∀ f g → mass (λ ω → f ω + g ω) ≡ mass f + mass g
      mass-+ f g = Relation.Binary.PropositionalEquality.trans
        (total-cong (λ ω → N.*-distribˡ-+ (μ ω) (f ω) (g ω)) outcomes) (total-+ _ _ outcomes)
        where import Relation.Binary.PropositionalEquality

      singles-hits : ∀ As → singles As ≡ mass (hits As)
      singles-hits [] = Relation.Binary.PropositionalEquality.sym (Relation.Binary.PropositionalEquality.trans
        (total-cong (λ ω → N.*-zeroʳ (μ ω)) outcomes) (Probability.Finite.total-zero outcomes))
        where import Relation.Binary.PropositionalEquality; import Probability.Finite
      singles-hits (A ∷ As) = Relation.Binary.PropositionalEquality.trans (cong (mass (λ ω → bit (A ω)) +_) (singles-hits As))
        (Relation.Binary.PropositionalEquality.sym (mass-+ (λ ω → bit (A ω)) (hits As)))
        where import Relation.Binary.PropositionalEquality

      doubles-pairs : ∀ As → doubles As ≡ mass (pairs As)
      doubles-pairs [] = Relation.Binary.PropositionalEquality.sym (Relation.Binary.PropositionalEquality.trans
        (total-cong (λ ω → N.*-zeroʳ (μ ω)) outcomes) (Probability.Finite.total-zero outcomes))
        where import Relation.Binary.PropositionalEquality; import Probability.Finite
      doubles-pairs (A ∷ As) = Relation.Binary.PropositionalEquality.trans (cong (mass (λ ω → bit (A ω) * hits As ω) +_) (doubles-pairs As))
        (Relation.Binary.PropositionalEquality.sym (mass-+ (λ ω → bit (A ω) * hits As ω) (pairs As)))
        where import Relation.Binary.PropositionalEquality

    bonferroni : ∀ As → singles As ≤ mass (λ ω → bit (any As ω)) + doubles As
    bonferroni As = N.≤-trans (N.≤-reflexive (singles-hits As))
      (N.≤-trans (total-mono (λ ω → N.*-monoʳ-≤ (μ ω) (pointwise As ω)) outcomes)
        (N.≤-reflexive (Relation.Binary.PropositionalEquality.trans (mass-+ (λ ω → bit (any As ω)) (pairs As))
          (cong (mass (λ ω → bit (any As ω)) +_) (Relation.Binary.PropositionalEquality.sym (doubles-pairs As))))))
      where import Relation.Binary.PropositionalEquality
