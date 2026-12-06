{-# OPTIONS --safe --without-K #-}
-- Relate list-vector enumeration to the existing functional-word enumeration.
module Probability.WordEnumeration where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Vec.Base as V using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.Finite using (Finite; bool; vectors≡; vectors; sum-cons)
open import Probability.FixedWeight using (Vector; cons; weight; weight-cong; count; count-total; fixed-weight-count)
import Probability.FixedWeight as FW
open import Probability.ListTotals using (total-++; total-map)

-- Functional observations must respect pointwise equality of words.
sum-words : ∀ n (f : Vector n → ℕ) →
  (∀ {x y} → (∀ i → x i ≡ y i) → f x ≡ f y) →
  Finite.sum (vectors≡ bool n) (λ v → f (lookup v)) ≡ FW.total f (FW.vectors n)
sum-words zero f ext = cong (_+ 0) (ext (λ ()))
sum-words (suc n) f ext = trans (sum-cons bool n (λ v → f (lookup v)))
  (trans (cong₂ _+_ (half false) (trans (cong (_+ 0) (half true)) (N.+-identityʳ _)))
    (sym (trans (total-++ f (Data.List.Base.map (cons false) (FW.vectors n)) (Data.List.Base.map (cons true) (FW.vectors n)))
      (cong₂ _+_ (total-map f (cons false) (FW.vectors n)) (total-map f (cons true) (FW.vectors n))))))
  where
  import Data.Fin.Base as F
  import Data.List.Base
  half : ∀ b → Finite.sum (vectors≡ bool n) (λ v → f (lookup (b V.∷ v))) ≡ FW.total (λ v → f (cons b v)) (FW.vectors n)
  half b = trans (Finite.sum-cong (vectors bool n) (λ v → ext (λ { F.zero → refl ; (F.suc i) → refl })))
    (sum-words n (λ v → f (cons b v)) (λ e → ext (λ { F.zero → refl ; (F.suc i) → e i })))

weight-count : ∀ n w → count (λ v → weight (lookup v) ≡ᵇ w) (Finite.elements (vectors≡ bool n)) ≡ FW.choose n w
weight-count n w = trans (count-total _ (Finite.elements (vectors≡ bool n)))
  (trans (sum-words n (λ x → if weight x ≡ᵇ w then 1 else 0)
    (λ e → cong (λ z → if z ≡ᵇ w then 1 else 0) (weight-cong e)))
    (trans (sym (count-total _ (FW.vectors n))) (fixed-weight-count n w)))

example : count (λ v → weight (lookup v) ≡ᵇ 2) (Finite.elements (vectors≡ bool 4)) ≡ 6
example = weight-count 4 2

open import Data.Nat.Base using (_≤_; z≤n; s≤s)
open import Data.Vec.Base using ([]; _∷_)

-- A canonical word with w leading ones exists whenever w ≤ n.
fixed-vector : ∀ n w → w ≤ n → Vec Bool n
fixed-vector zero zero le = []
fixed-vector (suc n) zero le = false ∷ fixed-vector n zero z≤n
fixed-vector (suc n) (suc w) (s≤s le) = true ∷ fixed-vector n w le

fixed-vector-weight : ∀ n w (le : w ≤ n) → weight (lookup (fixed-vector n w le)) ≡ w
fixed-vector-weight zero zero le = refl
fixed-vector-weight (suc n) zero le = fixed-vector-weight n zero z≤n
fixed-vector-weight (suc n) (suc w) (s≤s le) = cong suc (fixed-vector-weight n w le)

fixed-example : fixed-vector 4 2 (s≤s (s≤s z≤n)) ≡ true ∷ true ∷ false ∷ false ∷ []
fixed-example = refl
