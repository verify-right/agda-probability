{-# OPTIONS --safe --without-K #-}
-- ℤ/5 instance of `HypergraphMoment.mixed-energy`: supports of sizes
-- a = 2 and b = 3. The pair lists {x, x + h} are built by arithmetic mod 5;
-- their hypotheses hold by computation. The theorem gives
--   4·Σ_{A,B} E(A, B) = C(5,2)·C(5,3)·(4·6 + 2·6) = 3600,
-- so E[E(A, B)] = 900/100 = 9 = 6 + 2·1·3·2/4; `direct` evaluates the sum.
module Probability.MixedEnergyExample where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _%_; _≡ᵇ_; s≤s; z≤n)
open import Data.Bool.Base using (_∨_)
open import Data.Fin.Base using (Fin; toℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (Vector; vectors; total; weight)
open import Probability.HypergraphMoment using (energy; mixed-energy)

shifts : List (Fin 4)
shifts = zero ∷ suc zero ∷ suc (suc zero) ∷ suc (suc (suc zero)) ∷ []

-- {x, x + h} ⊆ ℤ/5 for the nonzero shift h = 1 + k.
edge : Fin 4 → ℕ → Vector 5
edge k x i = (toℕ i ≡ᵇ x) ∨ (toℕ i ≡ᵇ (x + suc (toℕ k)) % 5)

pair : Fin 4 → List (Vector 5)
pair k = map (edge k) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ [])

pair-weight : ∀ k → All (λ e → weight e ≡ 2) (pair k)
pair-weight zero = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []
pair-weight (suc zero) = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []
pair-weight (suc (suc zero)) = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []
pair-weight (suc (suc (suc zero))) = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []

E′ = energy shifts pair pair-weight (λ _ → refl) refl

direct : total (λ A → total (λ B → E′ 2 3 A B) (vectors 5)) (vectors 5) ≡ 900
direct = refl

-- The general theorem at the same instance.
theorem : 4 * total (λ A → total (λ B → E′ 2 3 A B) (vectors 5)) (vectors 5) ≡ 3600
theorem = mixed-energy shifts pair pair-weight (λ _ → refl) refl 2 3 (s≤s (s≤s z≤n)) (s≤s (s≤s z≤n))
