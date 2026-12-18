{-# OPTIONS --safe --without-K #-}
-- Exchangeability of i.i.d. coordinates conditioned on a symmetric
-- statistic (Model 2 of ePrint 2026/795).
--
-- Coordinates z : Fin n → A carry the product mass Π_i w(z_i). For every
-- permutation π, the mass of z ∘ π equals the mass of z (`mass-permute`),
-- and so does Σ_i s(z_i) for any s (`statistic-permute`). Hence the law
-- of z conditioned on Σ_i s(z_i) = S is invariant under permuting
-- coordinates: the conditional law is exchangeable. With s the identity on
-- integer coordinates this is i.i.d. conditioned on the total sum; with s
-- the parity map it is the binary reduction, which remains exchangeable
-- because composing with a coordinatewise map commutes with permutation
-- (`map-permute`). This is a statement about the model only; actual HQC
-- noise is not exchangeable.
module Probability.Exchangeable where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (*-1-commutativeMonoid; +-0-commutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.Properties.CommutativeMonoid.Sum as Sum

module Π = Sum *-1-commutativeMonoid
module Σ = Sum +-0-commutativeMonoid

mass : ∀ {A : Set} {n} (w : A → ℕ) → (Fin n → A) → ℕ
mass w z = Π.sum (λ i → w (z i))

statistic : ∀ {A : Set} {n} (s : A → ℕ) → (Fin n → A) → ℕ
statistic s z = Σ.sum (λ i → s (z i))

mass-permute : ∀ {A : Set} {n} (w : A → ℕ) (z : Fin n → A) (π : Permutation n n) →
  mass w z ≡ mass w (λ i → z (π ⟨$⟩ʳ i))
mass-permute w z π = Π.sum-permute (λ i → w (z i)) π

statistic-permute : ∀ {A : Set} {n} (s : A → ℕ) (z : Fin n → A) (π : Permutation n n) →
  statistic s z ≡ statistic s (λ i → z (π ⟨$⟩ʳ i))
statistic-permute s z π = Σ.sum-permute (λ i → s (z i)) π

-- Coordinatewise maps commute with permutations (definitionally).
map-permute : ∀ {A B : Set} {n} (f : A → B) (z : Fin n → A) (π : Permutation n n) →
  (λ i → f (z (π ⟨$⟩ʳ i))) ≡ (λ i → f ((λ j → z (π ⟨$⟩ʳ j)) i))
map-permute f z π = refl
