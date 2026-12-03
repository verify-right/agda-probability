{-# OPTIONS --safe --without-K #-}
-- Matrices over a semiring as functions of two finite indices, with the
-- product, the identity and the transpose, and the monoid laws of the
-- product. Equality is entrywise equality in the semiring.
open import Algebra.Bundles using (Semiring)
module Matrix.Base {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Algebra.Properties.Semiring.Sum R public using (sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.Monoid.Sum +-monoid as Sum
open import Relation.Binary.Reasoning.Setoid setoid

Matrix : ℕ → ℕ → Set c
Matrix m n = Fin m → Fin n → Carrier

infix 4 _≋_
_≋_ : ∀ {m n} → Matrix m n → Matrix m n → Set ℓ
A ≋ B = ∀ i j → A i j ≈ B i j

≋-refl : ∀ {m n} {A : Matrix m n} → A ≋ A
≋-refl i j = refl
≋-sym : ∀ {m n} {A B : Matrix m n} → A ≋ B → B ≋ A
≋-sym e i j = sym (e i j)
≋-trans : ∀ {m n} {A B C : Matrix m n} → A ≋ B → B ≋ C → A ≋ C
≋-trans e f i j = trans (e i j) (f i j)

infixl 7 _·_
_·_ : ∀ {m k n} → Matrix m k → Matrix k n → Matrix m n
(A · B) i j = sum (λ l → A i l * B l j)

-- The Kronecker delta, by recursion on both indices.
I : ∀ {n} → Matrix n n
I zero zero = 1#
I zero (suc j) = 0#
I (suc i) zero = 0#
I (suc i) (suc j) = I i j

O : ∀ {m n} → Matrix m n
O i j = 0#

infix 10 _ᵀ
_ᵀ : ∀ {m n} → Matrix m n → Matrix n m
(A ᵀ) i j = A j i

·-cong : ∀ {m k n} {A A′ : Matrix m k} {B B′ : Matrix k n} → A ≋ A′ → B ≋ B′ → A · B ≋ A′ · B′
·-cong {k = k} e f i j = sum-cong-≋ {k} (λ l → *-cong (e i l) (f l j))

sum-zero : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
sum-zero = Sum.sum-replicate-zero

-- Σ_l δ_il f_l = f_i and Σ_l f_l δ_lj = f_j.
delta-left : ∀ {n} (i : Fin n) (f : Fin n → Carrier) → sum (λ l → I i l * f l) ≈ f i
delta-left {ℕ.suc n} zero f = begin
  1# * f zero + sum (λ l → 0# * f (suc l))  ≈⟨ +-cong (*-identityˡ _) (trans (sum-cong-≋ {n} (λ l → zeroˡ _)) (sum-zero n)) ⟩
  f zero + 0#                               ≈⟨ +-identityʳ _ ⟩
  f zero                                    ∎
delta-left {ℕ.suc n} (suc i) f = trans (+-cong (zeroˡ _) (delta-left i (λ l → f (suc l)))) (+-identityˡ _)

delta-right : ∀ {n} (j : Fin n) (f : Fin n → Carrier) → sum (λ l → f l * I l j) ≈ f j
delta-right {ℕ.suc n} zero f = begin
  f zero * 1# + sum (λ l → f (suc l) * 0#)  ≈⟨ +-cong (*-identityʳ _) (trans (sum-cong-≋ {n} (λ l → zeroʳ _)) (sum-zero n)) ⟩
  f zero + 0#                               ≈⟨ +-identityʳ _ ⟩
  f zero                                    ∎
delta-right {ℕ.suc n} (suc j) f = trans (+-cong (zeroʳ _) (delta-right j (λ l → f (suc l)))) (+-identityˡ _)

·-identityˡ : ∀ {m n} (A : Matrix m n) → I · A ≋ A
·-identityˡ A i j = delta-left i (λ l → A l j)

·-identityʳ : ∀ {m n} (A : Matrix m n) → A · I ≋ A
·-identityʳ A i j = delta-right j (λ l → A i l)

·-assoc : ∀ {m k l n} (A : Matrix m k) (B : Matrix k l) (C : Matrix l n) → (A · B) · C ≋ A · (B · C)
·-assoc {k = k} {l} A B C i j = begin
  sum (λ q → sum (λ p → A i p * B p q) * C q j)    ≈⟨ sum-cong-≋ {l} (λ q → *-distribʳ-sum {k} (C q j) (λ p → A i p * B p q)) ⟩
  sum (λ q → sum (λ p → A i p * B p q * C q j))    ≈⟨ ∑-comm {l} {k} (λ q p → A i p * B p q * C q j) ⟩
  sum (λ p → sum (λ q → A i p * B p q * C q j))    ≈⟨ sum-cong-≋ {k} (λ p → sum-cong-≋ {l} (λ q → *-assoc _ _ _)) ⟩
  sum (λ p → sum (λ q → A i p * (B p q * C q j)))  ≈⟨ sum-cong-≋ {k} (λ p → *-distribˡ-sum {l} (A i p) (λ q → B p q * C q j)) ⟨
  sum (λ p → A i p * sum (λ q → B p q * C q j))    ∎

·-zeroʳ : ∀ {m k n} (A : Matrix m k) → A · O {k} {n} ≋ O
·-zeroʳ {k = k} A i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)
