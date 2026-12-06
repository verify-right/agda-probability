{-# OPTIONS --safe --without-K #-}
-- A duplicate-free list cannot exceed a finite setoid's enumeration.
module Probability.FiniteCardinality where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.Any as Any using (Any; here; there)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Bundles using (Setoid)
import Data.Empty
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
import Data.List.Relation.Unary.Unique.Setoid as Unique
open import Probability.FixedWeight using (count; count-total; total; total-cong)
open import Probability.Finite using (Finite; total-one; total-swap; total-mono; count-absent; lookup-all)

module Bound {ℓ} (S : Setoid 0ℓ ℓ) (F : Finite S) where
  open Setoid S using (Carrier; _≈_) renaming (sym to ≈-sym; trans to ≈-trans)
  open Finite F

  -- A unique list contains at most one element equal to a fixed point.
  count-unique : ∀ (x : Carrier) xs → Unique.Unique S xs → count (λ y → does (x ≟ y)) xs ≤ 1
  count-unique x [] Unique.[] = z≤n
  count-unique x (y ∷ ys) (apart Unique.∷ unique) with x ≟ y
  ... | no _ = count-unique x ys unique
  ... | yes x≈y = subst (λ z → suc z ≤ 1) (sym none) (s≤s z≤n)
    where
    not-in-tail : Any (x ≈_) ys → Data.Empty.⊥
    not-in-tail hit with lookup-all apart hit
    ... | z , y≉z , x≈z = y≉z (≈-trans (≈-sym x≈y) x≈z)
    none : count (λ z → does (x ≟ z)) ys ≡ 0
    none = count-absent (x ≟_) ys not-in-tail

  -- A unique list whose elements satisfy a predicate is bounded by the
  -- number of matching points in the finite enumeration.
  unique-filter-size : ∀ (p : Carrier → Data.Bool.Base.Bool) →
    (∀ {x y} → x ≈ y → p x ≡ p y) → ∀ xs → Unique.Unique S xs →
    All (λ x → p x ≡ Data.Bool.Base.true) xs →
    length xs ≤ count p elements
  unique-filter-size p respects xs unique all-p = N.≤-trans (N.≤-reflexive (sym (total-one xs)))
    (N.≤-trans (N.≤-reflexive (total-cong (λ x → sym (trans (sym (count-total _ elements)) (once x))) xs))
      (N.≤-trans (N.≤-reflexive (total-swap (λ x y → if does (x ≟ y) then 1 else 0) xs elements))
        (N.≤-trans (total-mono point elements) (N.≤-reflexive (sym (count-total p elements))))))
    where
    point : ∀ y → total (λ x → if does (x ≟ y) then 1 else 0) xs ≤ (if p y then 1 else 0)
    point y with p y in py
    ... | Data.Bool.Base.true = subst (_≤ 1)
      (trans (count-total (λ x → does (y ≟ x)) xs)
        (total-cong (λ x → cong (λ z → if z then 1 else 0) (does-sym y x)) xs))
      (count-unique y xs unique)
    ... | Data.Bool.Base.false = N.≤-reflexive (trans (sym (trans (count-total (λ x → does (y ≟ x)) xs)
      (total-cong (λ x → cong (λ z → if z then 1 else 0) (does-sym y x)) xs)))
      (count-absent (y ≟_) xs absent))
      where
      absent : Any (y ≈_) xs → Data.Empty.⊥
      absent hit with lookup-all all-p hit
      ... | x , px , y≈x with trans (sym py) (trans (respects y≈x) px)
      ... | ()

  -- The unrestricted bound is the constant-true specialization.
  unique-size : ∀ xs → Unique.Unique S xs → length xs ≤ size
  unique-size xs unique = N.≤-trans
    (unique-filter-size (λ _ → Data.Bool.Base.true) (λ _ → refl) xs unique (all-true xs))
    (N.≤-reflexive (trans (count-total (λ _ → Data.Bool.Base.true) elements) (total-one elements)))
    where
    all-true : ∀ ys → All (λ _ → Data.Bool.Base.true ≡ Data.Bool.Base.true) ys
    all-true [] = All.[]
    all-true (y ∷ ys) = refl All.∷ all-true ys
