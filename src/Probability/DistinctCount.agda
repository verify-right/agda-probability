{-# OPTIONS --safe --without-K #-}
-- Counting from bounds on lists of distinct witnesses.
--
-- The listed elements of a finite setoid are pairwise inequivalent
-- (`elements-distinct`). Hence the elements satisfying a decidable
-- predicate P form a list of distinct witnesses of P whose length is the
-- count of P (`selected`). A bound on the length of every such list, for
-- example a root bound for a nonzero polynomial
-- (`Polynomial.Roots.IntegralDomain.roots-bound`), therefore bounds the
-- count (`count-bound`).
module Probability.DistinctCount where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; filter)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (all-filter)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Probability.FixedWeight using (count)
open import Probability.Finite using (Finite)

-- A decided predicate counted on a list.
count-length : ∀ {a} {A : Set} {X : A → Set a} (d : ∀ x → Dec (X x)) xs →
  count (λ x → does (d x)) xs ≡ length (filter d xs)
count-length d [] = refl
count-length d (x ∷ xs) with d x
... | yes _ = cong suc (count-length d xs)
... | no _ = count-length d xs

-- A zero count means no listed element satisfies the predicate.
count-zero : ∀ {a} {A : Set} {X : A → Set a} (d : ∀ x → Dec (X x)) xs →
  count (λ x → does (d x)) xs ≡ 0 → All (λ x → ¬ X x) xs
count-zero d [] _ = []
count-zero d (x ∷ xs) e with d x
... | no ¬p = ¬p ∷ count-zero d xs e

module _ {ℓ} {S : Setoid 0ℓ ℓ} (FS : Finite S) where
  open Setoid S using (Carrier; _≈_) renaming (refl to ≈-refl)
  open Finite FS using (elements; _≟_; once)

  Distinct : List Carrier → Set ℓ
  Distinct = AllPairs (λ a b → ¬ a ≈ b)

  private
    at-most-once : ∀ xs → (∀ x → count (λ y → does (x ≟ y)) xs ≤ 1) → Distinct xs
    at-most-once [] _ = []
    at-most-once (a ∷ xs) h = count-zero (a ≟_) xs rest ∷ at-most-once xs later
      where
      rest : count (λ y → does (a ≟ y)) xs ≡ 0
      rest with a ≟ a | h a
      ... | yes _ | s≤s le = NP.n≤0⇒n≡0 le
      ... | no ¬r | _ = ⊥-elim (¬r ≈-refl)

      later : ∀ x → count (λ y → does (x ≟ y)) xs ≤ 1
      later x = NP.≤-trans (NP.m≤n+m _ (if does (x ≟ a) then 1 else 0)) (h x)

  elements-distinct : Distinct elements
  elements-distinct = at-most-once elements (λ x → NP.≤-reflexive (once x))

  module _ {a} {X : Carrier → Set a} (d : ∀ x → Dec (X x)) where
    -- The listed elements satisfying X.
    selected : List Carrier
    selected = filter d elements

    selected-distinct : Distinct selected
    selected-distinct = AllPairsP.filter⁺ d elements-distinct

    selected-all : All X selected
    selected-all = all-filter d elements

    -- If every list of distinct witnesses of X has length ≤ n, at most n
    -- listed elements satisfy X.
    count-bound : ∀ {n} → (∀ xs → Distinct xs → All X xs → length xs ≤ n) →
      count (λ x → does (d x)) elements ≤ n
    count-bound bound = subst (_≤ _) (sym (count-length d elements))
      (bound selected selected-distinct selected-all)
