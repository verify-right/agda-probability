{-# OPTIONS --safe --without-K #-}
-- Two one-bit marginals can agree while their joint law differs.
module Probability.SandwichExample where

open import Data.Nat.Base using (ℕ; _≤_; _*_; z≤n)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Order N.+-*-commutativeSemiring using (Ordered)

ordered : Ordered _
ordered = record
  { _≤_ = _≤_
  ; ≤-reflexive = N.≤-reflexive
  ; ≤-trans = N.≤-trans
  ; +-mono = N.+-mono-≤
  ; *-mono-nonneg = λ {w} _ → N.*-monoʳ-≤ w
  ; 0≤1 = z≤n
  }

open import Probability.Weights N.+-*-commutativeSemiring
open import Probability.Sandwich N.+-*-commutativeSemiring ordered

w : Weights 2
w _ = 1

flip : Fin 2 → Fin 2
flip zero = suc zero
flip (suc zero) = zero

value : Fin 2 → ℕ
value zero = 0
value (suc zero) = 1

-- The reference pair is (i,i); the target pair is (i,1-i).
ref target : Fin 2 → Fin 2 → ℕ
ref zero i = value i
ref (suc zero) i = value i
target zero i = value i
target (suc zero) i = value (flip i)

same-first : ∀ i → map (λ j → j) w i ≡ map (λ j → j) w i
same-first _ = refl

same-second : ∀ i → map (λ j → j) w i ≡ map flip w i
same-second zero = refl
same-second (suc zero) = refl

feature-match : ∀ k → E w (ref k) ≡ E w (target k)
feature-match zero = marginal-feature w w (λ i → i) (λ i → i) value same-first
feature-match (suc zero) = marginal-feature w w (λ i → i) flip value same-second

-- Both sums have mass two. The theorem obtains the comparison from
-- marginal matching, independently of the joint correlations.
sum-bounds : E w (λ i → sum (λ k → ref k i)) ≤ E w (λ i → sum (λ k → target k i)) ×
  E w (λ i → sum (λ k → target k i)) ≤ E w (λ i → sum (λ k → ref k i))
sum-bounds = feature-bounds {u = w} {v = w} (λ _ → z≤n)
  (λ i → sum (λ k → target k i)) ref target ref target
  (λ _ → N.≤-refl) (λ _ → N.≤-refl) feature-match feature-match

-- Their joint event differs: equal marginals do not make all functions match.
joint-reference : E w (λ i → ref zero i * ref (suc zero) i) ≡ 1
joint-reference = refl
joint-target : E w (λ i → target zero i * target (suc zero) i) ≡ 0
joint-target = refl
