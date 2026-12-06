{-# OPTIONS --safe --without-K #-}
-- Coverage of independent selections from unequal populations.
--
-- Selection i is uniform on a list Iᵢ (size tᵢ) and the disclosed set is
-- a test Aᵢ. Over the product space Π Iᵢ (`product`), the selections
-- that are disclosed in every coordinate number Π |Aᵢ ∩ Iᵢ|
-- (`all-disclosed`); with |Iᵢ| = tᵢ this is
--   Pr[all selected leaves are disclosed] = Π |Aᵢ| / tᵢ.
-- Independence is the product structure of the sample space; it is a
-- hypothesis about how the selections are drawn (FIPS 205 FORS indices
-- from a uniform digest), not a property of a concrete hash.
-- `Occupancy.all-tuples` is the special case Iᵢ = I, Aᵢ = A.
module Probability.Coverage where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.List.Base using (List; []; _∷_; map; concatMap)
open import Data.Nat.ListAction using () renaming (product to prodℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Probability.FixedWeight using (count; count-++; count-map; count-none; total; total-cong)

-- Cartesian product of a list of populations, as lists of selections.
product : ∀ {A : Set} → List (List A) → List (List A)
product [] = [] ∷ []
product (I ∷ Is) = concatMap (λ e → map (e ∷_) (product Is)) I

-- Every coordinate passes its own test.
disclosed : ∀ {A : Set} → List (A → Bool) → List A → Bool
disclosed [] [] = true
disclosed (P ∷ Ps) (e ∷ s) = P e ∧ disclosed Ps s
disclosed _ _ = false

private
  count-concatMap : ∀ {A B : Set} (p : B → Bool) (f : A → List B) xs →
    count p (concatMap f xs) ≡ total (λ x → count p (f x)) xs
  count-concatMap p f [] = refl
  count-concatMap p f (x ∷ xs) = trans (count-++ p (f x) (concatMap f xs)) (cong (count p (f x) +_) (count-concatMap p f xs))

  gate : ∀ {A : Set} (b : Bool) (g : A → Bool) xs → count (λ s → b ∧ g s) xs ≡ (if b then count g xs else 0)
  gate true g xs = refl
  gate false g xs = count-none _ (λ _ → refl) xs

  gated-total : ∀ {A : Set} (p : A → Bool) c xs → total (λ e → if p e then c else 0) xs ≡ count p xs * c
  gated-total p c [] = refl
  gated-total p c (x ∷ xs) with p x
  ... | true = cong (c +_) (gated-total p c xs)
  ... | false = gated-total p c xs


module _ {A : Set} where
  open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

  -- Coordinate i: (test Aᵢ, population Iᵢ).
  all-disclosed : ∀ (Ps : List ((A → Bool) × List A)) →
    count (disclosed (map proj₁ Ps)) (product (map proj₂ Ps)) ≡ prodℕ (map (λ { (P , I) → count P I }) Ps)
  all-disclosed [] = refl
  all-disclosed ((P , I) ∷ Ps) =
    trans (count-concatMap _ (λ e → map (e ∷_) (product (map proj₂ Ps))) I)
    (trans (total-cong (λ e → trans (count-map (disclosed (P ∷ map proj₁ Ps)) (e ∷_) (product (map proj₂ Ps)))
                                (trans (gate (P e) _ (product (map proj₂ Ps))) (cong (λ c → if P e then c else 0) (all-disclosed Ps)))) I)
           (gated-total P _ I))

-- Leaves {0,…,3} and {0,…,5}; disclosed {0,1} and {0,1,2}: 2·3 = 6 of 24.
private
  open import Data.Nat.Base using (_<ᵇ_)
  open import Data.List.Base using (upTo)
  open import Data.Product.Base using (_,_)
  example : count (disclosed ((_<ᵇ 2) ∷ (_<ᵇ 3) ∷ [])) (product (upTo 4 ∷ upTo 6 ∷ [])) ≡ 6
  example = refl
