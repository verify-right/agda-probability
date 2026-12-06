{-# OPTIONS --safe --without-K #-}
-- Independent key draws with shared coins, as an unnormalized finite sum.
-- This is finite sum-product interchange, not a bound on failure moments.
-- Related setting: "Failing Gracefully", https://eprint.iacr.org/2022/365.
module Probability.SharedCoins where

open import Data.Nat.Base using (ℕ; _*_; _^_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; map)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.ListTotals using (total-scale)
open import Probability.Finite using (total-swap)
open import Probability.JointInclusion using (tuples; product; power-tuples)

module _ {K C : Set} (keys : List K) (coins : List C)
  (key-weight : K → ℕ) (coin-weight : C → ℕ) (failure : K → C → Bool) where

  indicator : Bool → ℕ
  indicator b = if b then 1 else 0

  -- For a fixed coin outcome, this counts weighted failing keys.
  failure-mass : C → ℕ
  failure-mass r = total (λ k → key-weight k * indicator (failure k r)) keys

  -- Coin r is held fixed across all keys in each product.
  shared-key-moment : ∀ s →
    total (λ r → coin-weight r * failure-mass r ^ s) coins ≡
    total (λ ks → total (λ r → coin-weight r *
      product (map (λ k → key-weight k * indicator (failure k r)) ks)) coins) (tuples s keys)
  shared-key-moment s = trans
    (total-cong (λ r → cong (coin-weight r *_) (power-tuples (λ k → key-weight k * indicator (failure k r)) keys s)) coins)
    (trans (total-cong (λ r → sym (total-scale (coin-weight r) _ (tuples s keys))) coins)
      (total-swap _ coins (tuples s keys)))

private
  open import Data.Nat.Base using (_≡ᵇ_)
  open import Data.List.Base using ([]; _∷_)
  open import Relation.Binary.PropositionalEquality using (refl)
  two : List ℕ
  two = 0 ∷ 1 ∷ []

  -- Each of the two coin outcomes has one failing key. Both key draws
  -- reuse that coin, giving an unnormalized second moment of 2.
  example : total (λ r → failure-mass two two (λ _ → 1) (λ _ → 1) _≡ᵇ_ r ^ 2) two ≡ 2
  example = refl
