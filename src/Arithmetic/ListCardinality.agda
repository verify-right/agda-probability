{-# OPTIONS --safe --without-K #-}
module Arithmetic.ListCardinality where

-- Cardinality of finite sets presented as duplicate-free lists.
--
-- * `length-⊆`: a duplicate-free list contained in another list is no longer
--   (pigeonhole principle for lists).
-- * `length-inj`: an injective map sending a duplicate-free list into a list
--   shows `length xs ≤ length ys`.
-- * `tuples`: the finite product of a vector of lists; its length is the
--   product of the lengths, it is duplicate-free when the factors are, and
--   it contains exactly the vectors whose entries lie in the factors.

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-suc; *-mono-≤; ≤-reflexive; ≤-trans)
open import Data.List.Base using (List; []; _∷_; _++_; [_]; map; length; cartesianProductWith)
open import Data.List.Properties using (length-++; length-map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁻)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺; cartesianProductWith⁺)
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
open import Data.List.Relation.Unary.All using (All; lookup; [])
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Any.Properties using () renaming (cartesianProductWith⁺ to Any-cpw⁺)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Properties using (∷-injective)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)

private variable
  A B : Set

------------------------------------------------------------------------
-- Pigeonhole

private
  remove : ∀ {x : A} {xs : List A} (ys1 ys2 : List A) → All (x ≢_) xs
    → (∀ {z} → z ∈ xs → z ∈ ys1 ++ [ x ] ++ ys2) → ∀ {z} → z ∈ xs → z ∈ ys1 ++ ys2
  remove {x = x} ys1 ys2 nx sub {z} z∈ with ∈-++⁻ ys1 (sub z∈)
  ... | inj₁ z∈1 = ∈-++⁺ˡ z∈1
  ... | inj₂ z∈2 with ∈-++⁻ [ x ] z∈2
  ...   | inj₁ (here z≡x) = ⊥-elim (lookup nx z∈ (sym z≡x))
  ...   | inj₂ z∈3 = ∈-++⁺ʳ ys1 z∈3

  len-⊆ : ∀ {x : A} {xs ys : List A} (ys1 ys2 : List A) → ys ≡ ys1 ++ [ x ] ++ ys2
    → length xs ≤ length (ys1 ++ ys2) → suc (length xs) ≤ length ys
  len-⊆ {x = x} {xs} ys1 ys2 refl h =
    subst (suc (length xs) ≤_) (sym eq) (s≤s h)
    where
    eq : length (ys1 ++ [ x ] ++ ys2) ≡ suc (length (ys1 ++ ys2))
    eq = trans (length-++ ys1 {ys = [ x ] ++ ys2})
           (trans (+-suc (length ys1) (length ys2)) (cong suc (sym (length-++ ys1 {ys = ys2}))))

length-⊆ : ∀ {xs ys : List A} → Unique xs → (∀ {z} → z ∈ xs → z ∈ ys) → length xs ≤ length ys
length-⊆ {xs = []} [] _ = z≤n
length-⊆ {xs = x ∷ xs} (nx ∷ u) sub with ∈-∃++ (sub (here refl))
... | ys1 , ys2 , eq =
  len-⊆ {x = x} {xs} ys1 ys2 eq
    (length-⊆ u (remove {x = x} {xs} ys1 ys2 nx (λ z∈ → subst (_ ∈_) eq (sub (there z∈)))))

length-inj : ∀ {f : A → B} {xs ys} → (∀ {x y} → f x ≡ f y → x ≡ y) → Unique xs
  → (∀ {z} → z ∈ xs → f z ∈ ys) → length xs ≤ length ys
length-inj {f = f} {xs} {ys} inj u sub =
  subst (_≤ length ys) (length-map f xs) (length-⊆ (map⁺ inj u) helper)
  where
  helper : ∀ {z} → z ∈ map f xs → z ∈ ys
  helper z∈ with ∈-map⁻ f z∈
  ... | x , x∈ , refl = sub x∈

------------------------------------------------------------------------
-- Finite products

tuples : ∀ {m} → Vec (List A) m → List (Vec A m)
tuples []       = [] ∷ []
tuples (l ∷ ls) = cartesianProductWith _∷_ l (tuples ls)

prodLength : ∀ {m} → Vec (List A) m → ℕ
prodLength []       = 1
prodLength (l ∷ ls) = length l * prodLength ls

private
  length-cpw : ∀ {C : Set} (f : A → B → C) xs ys → length (cartesianProductWith f xs ys) ≡ length xs * length ys
  length-cpw f []       ys = refl
  length-cpw f (x ∷ xs) ys =
    trans (length-++ (map (f x) ys))
      (trans (cong₂ _+_ (length-map (f x) ys) (length-cpw f xs ys)) refl)

length-tuples : ∀ {m} (ls : Vec (List A) m) → length (tuples ls) ≡ prodLength ls
length-tuples []       = refl
length-tuples (l ∷ ls) = trans (length-cpw _∷_ l (tuples ls)) (cong (length l *_) (length-tuples ls))

-- Entries of v lie in the corresponding factors.
data Within {A : Set} : ∀ {m} → Vec A m → Vec (List A) m → Set where
  []  : Within [] []
  _∷_ : ∀ {m x l} {v : Vec A m} {ls} → x ∈ l → Within v ls → Within (x ∷ v) (l ∷ ls)

∈-tuples : ∀ {m} {v : Vec A m} {ls} → Within v ls → v ∈ tuples ls
∈-tuples []         = here refl
∈-tuples (x∈ ∷ w) = Any-cpw⁺ _∷_ (λ { refl refl → refl }) x∈ (∈-tuples w)

data UniqueAll {A : Set} : ∀ {m} → Vec (List A) m → Set where
  []  : UniqueAll []
  _∷_ : ∀ {m l} {ls : Vec (List A) m} → Unique l → UniqueAll ls → UniqueAll (l ∷ ls)

Unique-tuples : ∀ {m} {ls : Vec (List A) m} → UniqueAll ls → Unique (tuples ls)
Unique-tuples []       = [] ∷ []
Unique-tuples (u ∷ us) = cartesianProductWith⁺ _∷_ ∷-injective u (Unique-tuples us)
