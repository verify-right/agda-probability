{-# OPTIONS --safe --without-K #-}
-- Conditional fixed-weight parity counts under a uniform word enumeration.
module Probability.ConditionalWord where

open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
import Data.Bool.Properties as B
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; map; length; lookup)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Probability.FixedWeight using (Vector; cons; weight; common; odd; vectors; count; choose)
open import Probability.ConditionalParityPermutation using (absent-any; absent-any-total; forced-any; forced-any-outside; forced-any-total; swap-mask)
import Probability.ConditionalList as CL
import Probability.Rational as R
open import Probability.Conditional using (given)
open import Data.Rational.Base as Q using (NonZero; _*_)

-- Expose the first word without changing the existing enumeration.
view : ∀ n → Σ (Vector n) (λ x → Σ (List (Vector n)) (λ xs → vectors n ≡ x ∷ xs))
view zero = (λ ()) , [] , refl
view (suc n) with view n
... | x , xs , eq rewrite eq = cons false x , (map (cons false) xs ++ map (cons true) (x ∷ xs)) , refl

module Sample (n : ℕ) where
  x = proj₁ (view n)
  xs = proj₁ (proj₂ (view n))
  enumeration = proj₂ (proj₂ (view n))
  word : Fin (suc (length xs)) → Vector n
  word i = lookup (x ∷ xs) i
  weights = R.weights (R.uniform (length xs))

  count-law : ∀ (A B : Vector n → Data.Bool.Base.Bool) →
    .{{nz : NonZero (R.Pr weights (λ i → B (word i)))}} →
    given weights (λ i → A (word i)) (λ i → B (word i)) Q.* R.ofℕ (count B (vectors n)) ≡
    R.ofℕ (count (λ v → A v ∧ B v) (vectors n))
  count-law A B {{nz}} = trans
    (cong (given weights (λ i → A (word i)) (λ i → B (word i)) Q.*_) (cong R.ofℕ (cong (count B) enumeration)))
    (trans (CL.given-count x xs A B {{nz}})
      (sym (cong R.ofℕ (cong (count (λ v → A v ∧ B v)) enumeration))))

-- Put an event after the two conjuncts of a conditioning predicate.
reorder : ∀ (a b c : Bool) → a ∧ (b ∧ c) ≡ b ∧ (c ∧ a)
reorder a b c = trans (B.∧-comm a (b ∧ c)) (B.∧-assoc b c a)

module Absent {n : ℕ} (A : Vector (suc n)) (i : Fin (suc n)) (r : ℕ) where
  open Sample (suc n)
  event = λ v → odd (common A v)
  condition = λ v → (weight v ≡ᵇ r) ∧ not (v i)
  p = λ v → event v ∧ condition v
  q = λ v → (weight v ≡ᵇ r) ∧ (not (v i) ∧ event v)

  rearrange : ∀ v → p v ≡ q v
  rearrange v = reorder (event v) (weight v ≡ᵇ r) (not (v i))

  probability-count : .{{nz : NonZero (R.Pr weights (λ j → condition (word j)))}} →
    given weights (λ j → event (word j)) (λ j → condition (word j)) Q.* R.ofℕ (choose n r) ≡
    R.ofℕ (count (λ v → (weight v ≡ᵇ r) ∧ odd (common (Probability.FixedWeight.tail (swap-mask A i)) v)) (vectors n))
  probability-count {{nz}} = trans
    (cong (given weights (λ j → event (word j)) (λ j → condition (word j)) Q.*_) (sym (cong R.ofℕ (absent-any-total i r))))
    (trans (count-law event condition {{nz}})
      (cong R.ofℕ (trans (Probability.FixedWeight.count-cong rearrange (vectors (suc n))) (absent-any A i r))))

module Present {n : ℕ} (A : Vector (suc n)) (i : Fin (suc n)) (r : ℕ) where
  open Sample (suc n)
  event = λ v → odd (common A v)
  condition = λ v → (weight v ≡ᵇ suc r) ∧ v i
  reordered : ∀ v → event v ∧ condition v ≡ (weight v ≡ᵇ suc r) ∧ (v i ∧ event v)
  reordered v = reorder (event v) (weight v ≡ᵇ suc r) (v i)

  in-mask : A i ≡ true →
    .{{nz : NonZero (R.Pr weights (λ j → condition (word j)))}} →
    given weights (λ j → event (word j)) (λ j → condition (word j)) Q.* R.ofℕ (choose n r) ≡
    R.ofℕ (count (λ v → (weight v ≡ᵇ r) ∧ not (odd (common (Probability.FixedWeight.tail (swap-mask A i)) v))) (vectors n))
  in-mask selected {{nz}} = trans
    (cong (given weights (λ j → event (word j)) (λ j → condition (word j)) Q.*_) (sym (cong R.ofℕ (forced-any-total i r))))
    (trans (count-law event condition {{nz}})
      (cong R.ofℕ (trans (Probability.FixedWeight.count-cong reordered (vectors (suc n))) (forced-any A i r selected))))

  outside-mask : A i ≡ false →
    .{{nz : NonZero (R.Pr weights (λ j → condition (word j)))}} →
    given weights (λ j → event (word j)) (λ j → condition (word j)) Q.* R.ofℕ (choose n r) ≡
    R.ofℕ (count (λ v → (weight v ≡ᵇ r) ∧ odd (common (Probability.FixedWeight.tail (swap-mask A i)) v)) (vectors n))
  outside-mask selected {{nz}} = trans
    (cong (given weights (λ j → event (word j)) (λ j → condition (word j)) Q.*_) (sym (cong R.ofℕ (forced-any-total i r))))
    (trans (count-law event condition {{nz}})
      (cong R.ofℕ (trans (Probability.FixedWeight.count-cong reordered (vectors (suc n))) (forced-any-outside A i r selected))))

module Example where
  open import Data.Fin.Base using (zero; suc)
  open import Data.Rational.Base using (_/_)
  open import Data.Integer.Base using (+_)
  A : Vector 4
  A = cons true (cons true (cons false (cons false (λ ()))))
  module E = Absent A (suc zero) 1
  module S = Sample 4
  one-third : given S.weights (λ j → E.event (S.word j)) (λ j → E.condition (S.word j)) ≡ (+ 1 / 3)
  one-third = refl
  checked-count : given S.weights (λ j → E.event (S.word j)) (λ j → E.condition (S.word j)) Q.* R.ofℕ 3 ≡ R.ofℕ 1
  checked-count = E.probability-count
  module P = Present A (suc zero) 1
  present-in-mask : given S.weights (λ j → P.event (S.word j)) (λ j → P.condition (S.word j)) Q.* R.ofℕ 3 ≡ R.ofℕ 2
  present-in-mask = P.in-mask refl
  module O = Present A (suc (suc zero)) 1
  present-outside-mask : given S.weights (λ j → O.event (S.word j)) (λ j → O.condition (S.word j)) Q.* R.ofℕ 3 ≡ R.ofℕ 2
  present-outside-mask = O.outside-mask refl
