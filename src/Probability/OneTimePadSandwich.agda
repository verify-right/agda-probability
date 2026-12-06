{-# OPTIONS --safe --without-K #-}
-- Two one-bit messages encrypted with the same uniformly chosen key.
-- Related: Arora and Barak, Computational Complexity, Definition 9.1,
-- https://theory.cs.princeton.edu/complexity/ab_cryptochap.pdf.
module Probability.OneTimePadSandwich where

open import Data.Nat.Base using (ℕ; _≤_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; _∨_; _xor_; if_then_else_)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Weights N.+-*-commutativeSemiring
open import Probability.SandwichExample using (ordered; w; ref; target; feature-match)
open import Probability.Sandwich N.+-*-commutativeSemiring ordered using (feature-bounds)

key : Data.Fin.Base.Fin 2 → Bool
key zero = false
key (suc zero) = true

encrypt : Bool → Data.Fin.Base.Fin 2 → ℕ
encrypt message i = if key i xor message then 1 else 0

reference-encryption : ∀ i → ref zero i ≡ encrypt false i × ref (suc zero) i ≡ encrypt false i
reference-encryption zero = refl Data.Product.Base., refl
reference-encryption (suc zero) = refl Data.Product.Base., refl

target-encryption : ∀ i → target zero i ≡ encrypt false i × target (suc zero) i ≡ encrypt true i
target-encryption zero = refl Data.Product.Base., refl
target-encryption (suc zero) = refl Data.Product.Base., refl

-- Reference encrypts (0,0), target encrypts (0,1). The event that at
-- least one target ciphertext bit is one holds for each key.
event : Data.Fin.Base.Fin 2 → ℕ
event i = if (target zero i ≡ᵇ 1) ∨ (target (suc zero) i ≡ᵇ 1) then 1 else 0

lower : ∀ i → sum {1} (λ _ → target zero i) ≤ event i
lower zero = z≤n
lower (suc zero) = s≤s z≤n

upper : ∀ i → event i ≤ sum (λ j → target j i)
upper zero = s≤s z≤n
upper (suc zero) = s≤s z≤n

-- The single-bit lower feature and two-bit union upper feature match
-- their reference expectations, even though joint events can differ.
certificate : E w (λ i → sum {1} (λ _ → ref zero i)) ≤ E w event ×
  E w event ≤ E w (λ i → sum (λ j → ref j i))
certificate = feature-bounds {K = 1} {J = 2} {u = w} {v = w} (λ _ → z≤n)
  event (λ _ i → ref zero i) (λ _ i → target zero i) ref target
  lower upper (λ _ → feature-match zero) feature-match

reference-event : Data.Fin.Base.Fin 2 → ℕ
reference-event i = if (ref zero i ≡ᵇ 1) ∨ (ref (suc zero) i ≡ᵇ 1) then 1 else 0

reference-count : E w reference-event ≡ 1
reference-count = refl
target-count : E w event ≡ 2
target-count = refl

