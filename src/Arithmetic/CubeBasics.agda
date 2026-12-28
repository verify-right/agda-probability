{-# OPTIONS --safe --without-K #-}
-- The Boolean cube {0,1}ⁿ as Vec Bool n: coordinate flips, the edge
-- relation and Hamming distance.  Vec has decidable propositional
-- equality, unlike functions Fin n → Bool.
module Arithmetic.CubeBasics where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (any?)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Bool.Properties as B using (not-involutive; _≟_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Properties using (≡-dec; ∷-injectiveˡ; ∷-injectiveʳ)
open import Data.Product.Base using (∃; _,_; proj₁)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; _≢_; module ≡-Reasoning)
open import Data.Empty using (⊥-elim)

Cube : ℕ → Set
Cube n = Vec Bool n

_≟ᶜ_ : ∀ {n} (x y : Cube n) → Dec (x ≡ y)
_≟ᶜ_ = ≡-dec B._≟_

-- Flip one coordinate.
flip : ∀ {n} → Fin n → Cube n → Cube n
flip zero    (b ∷ x) = not b ∷ x
flip (suc i) (b ∷ x) = b ∷ flip i x

flip-flip : ∀ {n} (i : Fin n) (x : Cube n) → flip i (flip i x) ≡ x
flip-flip zero    (b ∷ x) = cong (_∷ x) (not-involutive b)
flip-flip (suc i) (b ∷ x) = cong (b ∷_) (flip-flip i x)

flip-comm : ∀ {n} (i j : Fin n) (x : Cube n) → flip i (flip j x) ≡ flip j (flip i x)
flip-comm zero    zero    (b ∷ x) = refl
flip-comm zero    (suc j) (b ∷ x) = refl
flip-comm (suc i) zero    (b ∷ x) = refl
flip-comm (suc i) (suc j) (b ∷ x) = cong (b ∷_) (flip-comm i j x)

not-≢ : ∀ b → not b ≢ b
not-≢ true  ()
not-≢ false ()

-- A flip moves the point.
flip-moves : ∀ {n} (i : Fin n) (x : Cube n) → flip i x ≢ x
flip-moves zero    (b ∷ x) eq = not-≢ b (∷-injectiveˡ eq)
flip-moves (suc i) (b ∷ x) eq = flip-moves i x (∷-injectiveʳ eq)

-- The flipped coordinate is determined by the pair of endpoints.
flip-inj : ∀ {n} (i j : Fin n) (x : Cube n) → flip i x ≡ flip j x → i ≡ j
flip-inj zero    zero    x       _  = refl
flip-inj zero    (suc j) (b ∷ x) eq = ⊥-elim (not-≢ b (∷-injectiveˡ eq))
flip-inj (suc i) zero    (b ∷ x) eq = ⊥-elim (not-≢ b (sym (∷-injectiveˡ eq)))
flip-inj (suc i) (suc j) (b ∷ x) eq = cong suc (flip-inj i j x (∷-injectiveʳ eq))

-- Edges: y is obtained from x by one flip.
Adj : ∀ {n} → Cube n → Cube n → Set
Adj x y = ∃ λ i → y ≡ flip i x

Adj-sym : ∀ {n} {x y : Cube n} → Adj x y → Adj y x
Adj-sym {x = x} (i , refl) = i , sym (flip-flip i x)

-- The edge direction is unique.
Adj-unique : ∀ {n} {x y : Cube n} (a b : Adj x y) → proj₁ a ≡ proj₁ b
Adj-unique {x = x} (i , p) (j , q) = flip-inj i j x (trans (sym p) q)

Adj-dec : ∀ {n} (x y : Cube n) → Dec (Adj x y)
Adj-dec x y = any? (λ i → y ≟ᶜ flip i x)

-- Hamming distance.
hamming : ∀ {n} → Cube n → Cube n → ℕ
hamming []       []       = 0
hamming (a ∷ x) (b ∷ y) with a B.≟ b
... | yes _ = hamming x y
... | no  _ = suc (hamming x y)

hamming-refl : ∀ {n} (x : Cube n) → hamming x x ≡ 0
hamming-refl []      = refl
hamming-refl (a ∷ x) with a B.≟ a
... | yes _ = hamming-refl x
... | no  ne = ⊥-elim (ne refl)

hamming-flip : ∀ {n} (i : Fin n) (x : Cube n) → hamming x (flip i x) ≡ 1
hamming-flip zero (b ∷ x) with b B.≟ not b
... | yes eq = ⊥-elim (not-≢ b (sym eq))
... | no  _  = cong suc (hamming-refl x)
hamming-flip (suc i) (b ∷ x) with b B.≟ b
... | yes _ = hamming-flip i x
... | no ne = ⊥-elim (ne refl)

hamming-zero : ∀ {n} (x y : Cube n) → hamming x y ≡ 0 → x ≡ y
hamming-zero []      []      _ = refl
hamming-zero (a ∷ x) (b ∷ y) h with a B.≟ b | h
... | yes eq | h′ = cong₂ _∷_ eq (hamming-zero x y h′)
... | no _   | ()
