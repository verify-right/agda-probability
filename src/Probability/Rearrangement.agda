{-# OPTIONS --safe --without-K #-}
-- Σᵢ f(i)·f(σ i) ≤ Σᵢ f(i)² for natural-valued f and any permutation σ
-- (`permuted-product`), from 2ab ≤ a² + b² and Σ f(σ i)² = Σ f(i)².
-- A special case of the rearrangement inequality (Hardy–Littlewood–Pólya,
-- *Inequalities*, Thm. 368). In additive combinatorics with σ a
-- translation z ↦ z − d it says the shifted energy Σ m(z)m(z−d) is at most
-- the energy Σ m(z)² (stated with σ a translation).
module Probability.Rearrangement where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.Vec.Functional using (Vector)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum; sum-permute; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum +-*-semiring using (*-distribˡ-sum)
open import Data.Vec.Functional.Relation.Binary.Pointwise.Properties using (foldr-cong)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.CauchySchwarz using (am-gm)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

sum-mono : ∀ {n} {f g : Vector ℕ n} → (∀ i → f i ≤ g i) → sum f ≤ sum g
sum-mono = foldr-cong {S = _≤_} +-mono-≤ ≤-refl

sum-+ : ∀ {n} (f g : Vector ℕ n) → sum (λ i → f i + g i) ≡ sum f + sum g
sum-+ = ∑-distrib-+

sum-* : ∀ {n} c (f : Vector ℕ n) → sum (λ i → c * f i) ≡ c * sum f
sum-* c f = sym (*-distribˡ-sum c f)

permuted-product : ∀ {n} (σ : Permutation′ n) (f : Vector ℕ n) →
  sum (λ i → f i * f (σ ⟨$⟩ʳ i)) ≤ sum (λ i → f i * f i)
permuted-product σ f = *-cancelˡ-≤ 2 (begin
  2 * sum (λ i → f i * f (σ ⟨$⟩ʳ i))                      ≡⟨ sum-* 2 (λ i → f i * f (σ ⟨$⟩ʳ i)) ⟨
  sum (λ i → 2 * (f i * f (σ ⟨$⟩ʳ i)))                    ≤⟨ sum-mono {f = λ i → 2 * (f i * f (σ ⟨$⟩ʳ i))} {g = λ i → f i * f i + f (σ ⟨$⟩ʳ i) * f (σ ⟨$⟩ʳ i)} (λ i → am-gm (f i) (f (σ ⟨$⟩ʳ i))) ⟩
  sum (λ i → f i * f i + f (σ ⟨$⟩ʳ i) * f (σ ⟨$⟩ʳ i))      ≡⟨ sum-+ (λ i → f i * f i) (λ i → f (σ ⟨$⟩ʳ i) * f (σ ⟨$⟩ʳ i)) ⟩
  S + sum (λ i → f (σ ⟨$⟩ʳ i) * f (σ ⟨$⟩ʳ i))              ≡⟨ cong (S +_) (sum-permute (λ i → f i * f i) σ) ⟨
  S + S                                                   ≡⟨ cong (S +_) (+-identityʳ S) ⟨
  2 * S                                                   ∎)
  where
  open ≤-Reasoning
  S = sum (λ i → f i * f i)

-- Example: f = (1, 2, 3), σ swaps the first and last entries: 3 + 4 + 3 = 10 ≤ 14.
private
  open import Data.Fin.Permutation using (transpose)
  f₃ : Vector ℕ 3
  f₃ zero = 1
  f₃ (suc zero) = 2
  f₃ (suc (suc zero)) = 3

  example : sum (λ i → f₃ i * f₃ (transpose zero (suc (suc zero)) ⟨$⟩ʳ i)) ≡ 10
  example = refl
