{-# OPTIONS --safe --without-K #-}
-- Sums are invariant under reordering: lists with equal multiplicities
-- have equal totals.
--
-- For a type with decidable equality, mult a xs counts the occurrences
-- of a in xs. If mult a xs ≡ mult a zs for every a (xs and zs are equal
-- as multisets, i.e. permutations of each other), then
--   total g xs ≡ total g zs  for every weight g     (`reorder`),
-- and hence count p xs ≡ count p zs (`reorder-count`). Two corollaries
-- cover the usual uses:
-- * `reorder-map`: if f has a two-sided inverse h, a list zs and the
--   image list map f ys have equal multiplicities when
--   mult a zs ≡ mult (h a) ys; e.g. a uniform list of q-tuples of k-tuples
--   pushed through transposition (FORS digests), a permutation of
--   coordinates of fixed-weight words, or a reindexed product space;
-- * `enumeration`: two lists that each contain every element of A exactly
--   once (finite enumerations) give the same totals.
-- This is the finite, constructive counterpart of Finset.sum_bij /
-- Finset.sum_nbij' in Mathlib (Mathlib.Algebra.BigOperators.Basic).
open import Relation.Binary.Definitions using (DecidableEquality)
module Probability.Multiset {A : Set} (_≟_ : DecidableEquality A) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (count; count-total; total; total-cong)

[_] : Bool → ℕ
[ b ] = if b then 1 else 0

mult : A → List A → ℕ
mult a = count (λ y → does (y ≟ a))

-- Delete the first occurrence of x.
remove : A → List A → List A
remove x [] = []
remove x (z ∷ zs) with z ≟ x
... | yes _ = zs
... | no _ = z ∷ remove x zs

private
  no-suc : ∀ {n} → 0 ≡ suc n → ∀ {B : Set} → B
  no-suc ()

  swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (NP.+-assoc a b c)) (trans (cong (_+ c) (NP.+-comm a b)) (NP.+-assoc b a c))

total-remove : ∀ (g : A → ℕ) x zs {n} → mult x zs ≡ suc n → total g zs ≡ g x + total g (remove x zs)
total-remove g x [] ()
total-remove g x (z ∷ zs) h with z ≟ x
... | yes refl = refl
... | no _ = trans (cong (g z +_) (total-remove g x zs h)) (swap (g z) (g x) _)

mult-remove : ∀ x zs {n} → mult x zs ≡ suc n → ∀ a → mult a zs ≡ [ does (x ≟ a) ] + mult a (remove x zs)
mult-remove x [] () a
mult-remove x (z ∷ zs) h a with z ≟ x
... | yes refl = refl
... | no _ = trans (cong ([ does (z ≟ a) ] +_) (mult-remove x zs h a)) (swap [ does (z ≟ a) ] [ does (x ≟ a) ] _)

private
  self : ∀ x → [ does (x ≟ x) ] ≡ 1
  self x with x ≟ x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

reorder : ∀ (g : A → ℕ) xs zs → (∀ a → mult a xs ≡ mult a zs) → total g xs ≡ total g zs
reorder g [] [] h = refl
reorder g [] (z ∷ zs) h = no-suc (trans (h z) (cong (_+ mult z zs) (self z)))
reorder g (x ∷ xs) zs h =
  trans (cong (g x +_) (reorder g xs (remove x zs) rest)) (sym (total-remove g x zs present))
  where
  present : mult x zs ≡ suc (mult x xs)
  present = trans (sym (h x)) (cong (_+ mult x xs) (self x))
  rest : ∀ a → mult a xs ≡ mult a (remove x zs)
  rest a = NP.+-cancelˡ-≡ [ does (x ≟ a) ] _ _ (trans (h a) (mult-remove x zs present a))

reorder-count : ∀ (p : A → Bool) xs zs → (∀ a → mult a xs ≡ mult a zs) → count p xs ≡ count p zs
reorder-count p xs zs h = trans (count-total p xs) (trans (reorder _ xs zs h) (sym (count-total p zs)))

private
  total-map : ∀ {B : Set} (g : A → ℕ) (f : B → A) ys → total g (map f ys) ≡ total (λ b → g (f b)) ys
  total-map g f [] = refl
  total-map g f (y ∷ ys) = cong (g (f y) +_) (total-map g f ys)

  count-map′ : ∀ {B : Set} (p : A → Bool) (f : B → A) ys → count p (map f ys) ≡ count (λ b → p (f b)) ys
  count-map′ p f [] = refl
  count-map′ p f (y ∷ ys) = cong ([ p (f y) ] +_) (count-map′ p f ys)

-- Reindexing: zs has the multiplicities of the image of ys under f.
reorder-map : ∀ {B : Set} (g : A → ℕ) (f : B → A) zs ys →
  (∀ a → mult a zs ≡ count (λ b → does (f b ≟ a)) ys) → total g zs ≡ total (λ b → g (f b)) ys
reorder-map g f zs ys h = trans (reorder g zs (map f ys) (λ a → trans (h a) (sym (count-map′ _ f ys)))) (total-map g f ys)

-- Two enumerations of A (every element exactly once) have equal totals.
enumeration : ∀ (g : A → ℕ) xs zs → (∀ a → mult a xs ≡ 1) → (∀ a → mult a zs ≡ 1) → total g xs ≡ total g zs
enumeration g xs zs ex ez = reorder g xs zs (λ a → trans (ex a) (sym (ez a)))

-- A bijection f : B → A (inverse h) carries an enumeration of B to one of A.
module _ {B : Set} (_≟B_ : DecidableEquality B) (f : B → A) (h : A → B)
         (hf : ∀ b → h (f b) ≡ b) (fh : ∀ a → f (h a) ≡ a) where
  private
    agree : ∀ a b → does (f b ≟ a) ≡ does (b ≟B h a)
    agree a b with f b ≟ a | b ≟B h a
    ... | yes _ | yes _ = refl
    ... | no _ | no _ = refl
    ... | yes e | no ¬e = ⊥-elim (¬e (trans (sym (hf b)) (cong h e)))
    ... | no ¬e | yes e = ⊥-elim (¬e (trans (cong f e) (fh a)))

  -- Σ_{a ∈ xs} g a = Σ_{b ∈ ys} g (f b) for enumerations xs of A, ys of B.
  bijection : ∀ (g : A → ℕ) xs ys → (∀ a → mult a xs ≡ 1) → (∀ b → count (λ y → does (y ≟B b)) ys ≡ 1) →
    total g xs ≡ total (λ b → g (f b)) ys
  bijection g xs ys ex ey = reorder-map g f xs ys (λ a → trans (ex a) (sym (trans (Probability.FixedWeight.count-cong (agree a) ys) (ey (h a)))))
    where import Probability.FixedWeight
