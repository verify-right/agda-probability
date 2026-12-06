{-# OPTIONS --safe --without-K #-}
-- First-failure decomposition of a conjunction of disjunctions.
--
-- For events A₀, B₀, …, A_{h−1}, B_{h−1} on a finite weighted list,
--   Pr[∀i (Aᵢ ∨ Bᵢ)] ≤ Pr[∀i Aᵢ] + Σᵢ Pr[A₀ ∧ … ∧ A_{i−1} ∧ Bᵢ]   (`first-failure`).
-- On the left event either every Aᵢ holds, or there is a first i with
-- Aᵢ false; then Bᵢ holds and all earlier Aⱼ hold. The i-th term is Pr[Bᵢ]
-- under the weights restricted to A₀ ∧ … ∧ A_{i−1} (`chain`), so a
-- bound on each term may use the structure of that prefix, as in the
-- chained-digest bound `PQSB.shared_bound` (PQSB, pqsb-lean/PQSB/Shared.lean),
-- where Aᵢ is a distance test and Bᵢ an exceptional pair. No independence
-- is assumed; the inequality holds for every law.
module Probability.FirstFailure where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (total; total-+; total-cong)
open import Probability.Finite using (total-mono)

[_] : Bool → ℕ
[ true ] = 1
[ false ] = 0

module _ {X : Set} where
  Positions : Set
  Positions = List ((X → Bool) × (X → Bool))

  all-or all-A : Positions → X → Bool
  all-or [] x = true
  all-or ((A , B) ∷ ps) x = (A x ∨ B x) ∧ all-or ps x
  all-A [] x = true
  all-A ((A , B) ∷ ps) x = A x ∧ all-A ps x

  Pr : (X → ℕ) → (X → Bool) → List X → ℕ
  Pr w E xs = total (λ x → w x * [ E x ]) xs

  -- Σᵢ Pr_w[A₀ ∧ … ∧ A_{i−1} ∧ Bᵢ].
  chain : Positions → (X → ℕ) → List X → ℕ
  chain [] w xs = 0
  chain ((A , B) ∷ ps) w xs = Pr w B xs + chain ps (λ x → w x * [ A x ]) xs

  private
    and-mul : ∀ a b → [ a ∧ b ] ≡ [ a ] * [ b ]
    and-mul true b = sym (NP.+-identityʳ [ b ])
    and-mul false b = refl

    -- w·[(A ∨ B) ∧ R] ≤ (w·[A])·[R] + w·[B], pointwise.
    step : ∀ v a b r → v * [ (a ∨ b) ∧ r ] ≤ v * [ a ] * [ r ] + v * [ b ]
    step v true b r = NP.≤-trans (NP.≤-reflexive (cong (λ u → u * [ r ]) (sym (NP.*-identityʳ v)))) (NP.m≤m+n _ _)
    step v false true r = NP.≤-trans (NP.*-monoʳ-≤ v (le r)) (NP.m≤n+m _ _)
      where
      le : ∀ r → [ r ] ≤ 1
      le true = s≤s z≤n
      le false = z≤n
    step v false false r = NP.m≤n+m _ _

  first-failure : ∀ (ps : Positions) (w : X → ℕ) xs → Pr w (all-or ps) xs ≤ Pr w (all-A ps) xs + chain ps w xs
  first-failure [] w xs = NP.m≤m+n _ 0
  first-failure ((A , B) ∷ ps) w xs =
    NP.≤-trans (total-mono (λ x → step (w x) (A x) (B x) (all-or ps x)) xs)
    (NP.≤-trans (NP.≤-reflexive (total-+ (λ x → w x * [ A x ] * [ all-or ps x ]) (λ x → w x * [ B x ]) xs))
    (NP.≤-trans (NP.+-monoˡ-≤ (Pr w B xs) (first-failure ps (λ x → w x * [ A x ]) xs))
    (NP.≤-reflexive (trans (re (Pr (λ x → w x * [ A x ]) (all-A ps) xs) (chain ps (λ x → w x * [ A x ]) xs) (Pr w B xs))
       (cong (_+ (Pr w B xs + chain ps (λ x → w x * [ A x ]) xs)) (total-cong (λ x → trans (NP.*-assoc (w x) [ A x ] _) (cong (w x *_) (sym (and-mul (A x) (all-A ps x))))) xs))))))
    where
    re : ∀ p c b → p + c + b ≡ p + (b + c)
    re = solve-∀

-- Example on the 8 words of 3 bits, uniform: A₀ = bit 0, B₀ = bit 1,
-- A₁ = bit 1, B₁ = bit 2. The left side counts 5 words; the bound is
-- 2 + (4 + 2) = 8.
private
  open import Data.Nat.Base using (_/_; _%_; _≡ᵇ_)
  open import Data.List.Base using (upTo)
  half : ℕ → ℕ
  half x = x / 2
  bit : ℕ → ℕ → Bool
  bit zero x = (x % 2) ≡ᵇ 1
  bit (suc i) x = bit i (half x)
  ps : Positions
  ps = (bit 0 , bit 1) ∷ (bit 1 , bit 2) ∷ []
  left : Pr (λ _ → 1) (all-or ps) (upTo 8) ≡ 5
  left = refl
  right : Pr (λ _ → 1) (all-A ps) (upTo 8) + chain ps (λ _ → 1) (upTo 8) ≡ 8
  right = refl
