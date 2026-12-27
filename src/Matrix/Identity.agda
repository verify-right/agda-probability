{-# OPTIONS --safe --without-K #-}
-- The identity matrix is symmetric, so it selects an entry of a family from
-- either index:  Σ_i δ_ij f_i = f_j  (compare `Matrix.Base.delta-left`,
-- Σ_l δ_il f_l = f_i).
open import Algebra.Bundles using (Semiring)
module Matrix.Identity {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _*_; trans; *-congʳ; reflexive)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base R using (I; sum; sum-cong-≋; delta-left)

I-sym : ∀ {n} (i j : Fin n) → I i j ≡ I j i
I-sym zero zero = refl
I-sym zero (suc j) = refl
I-sym (suc i) zero = refl
I-sym (suc i) (suc j) = I-sym i j

delta-leftᵀ : ∀ {n} (j : Fin n) (f : Fin n → Carrier) → sum (λ i → I i j * f i) ≈ f j
delta-leftᵀ {n} j f = trans (sum-cong-≋ {n} (λ i → *-congʳ (reflexive (I-sym i j)))) (delta-left j f)
