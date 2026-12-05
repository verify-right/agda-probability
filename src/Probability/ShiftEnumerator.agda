{-# OPTIONS --safe --without-K #-}
-- Shift enumerators reduce to cyclic enumerators by relabelling.
--
-- For a weight T : Bool → Bool → ℕ and a map step on Fin n, put
--   E_step = Σ_x Π_i T(x_i, x_{step(i)})             (`enumerator`).
-- If a permutation π of the coordinates conjugates step to next,
-- π(next j) = step(π j) for all j (`Conjugates`), then (`relabel`)
--   E_step = E_next,
-- by reindexing the product along π and the word sum along x ↦ x ∘ π
-- (`Probability.WordSums.sum-permute`). For the shift i ↦ i + h on ℤ/n
-- with h a unit, π(j) = j·h; E_next is the cyclic enumerator tr Tⁿ
-- (`Matrix.Transfer.cycles`).
module Probability.ShiftEnumerator where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (*-1-commutativeMonoid)
open import Data.Bool.Base using (Bool)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector)
open import Probability.WordSums using (sum; sum-cong; sum-permute)
import Algebra.Properties.CommutativeMonoid.Sum *-1-commutativeMonoid as Π

module _ {n : ℕ} (T : Bool → Bool → ℕ) where

  weight : (Fin n → Fin n) → Vector n → ℕ
  weight step x = Π.sum (λ i → T (x i) (x (step i)))

  enumerator : (Fin n → Fin n) → ℕ
  enumerator step = sum (weight step)

  Conjugates : Permutation n n → (Fin n → Fin n) → (Fin n → Fin n) → Set
  Conjugates π next step = ∀ j → π ⟨$⟩ʳ (next j) ≡ step (π ⟨$⟩ʳ j)

  relabel : ∀ π next step → Conjugates π next step → enumerator step ≡ enumerator next
  relabel π next step conj = trans (sum-cong per-word) (sum-permute π (weight next) ext)
    where
    per-word : ∀ x → weight step x ≡ weight next (λ i → x (π ⟨$⟩ʳ i))
    per-word x = trans (Π.sum-permute (λ i → T (x i) (x (step i))) π)
      (Π.sum-cong-≗ (λ j → cong (T (x (π ⟨$⟩ʳ j))) (cong x (sym (conj j)))))
    ext : ∀ {u v : Vector n} → (∀ i → u i ≡ v i) → weight next u ≡ weight next v
    ext e = Π.sum-cong-≗ (λ i → cong₂ T (e i) (e _))
