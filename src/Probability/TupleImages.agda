{-# OPTIONS --safe --without-K #-}
-- Counting the image of independently constrained finite tuples.
module Probability.TupleImages where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _≤_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ; _×_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.Finite using (Finite; vectors≡; vectors; product; sum-product; module Map)
open import Probability.FixedWeight using (count; count-total)

valid : ∀ {A : Set} {k} → (Fin k → A → Bool) → Vec A k → Bool
valid {k = zero} q [] = true
valid {k = suc k} q (x ∷ xs) = q F.zero x ∧ valid (q ∘ F.suc) xs

-- A valid tuple satisfies the constraint at each position.
valid-at : ∀ {A : Set} {k} (q : Fin k → A → Bool) (xs : Vec A k) →
  valid q xs ≡ true → ∀ i → q i (lookup xs i) ≡ true
valid-at {k = suc k} q (x ∷ xs) ok F.zero with q F.zero x in e
... | true = refl
... | false with () ← ok
valid-at {k = suc k} q (x ∷ xs) ok (F.suc i) with q F.zero x in e
... | true = valid-at (q ∘ F.suc) xs ok i
... | false with () ← ok

indicator-product : ∀ {A : Set} (FA : Finite (P.setoid A)) {k} (q : Fin k → A → Bool) (xs : Vec A k) →
  (if valid q xs then 1 else 0) ≡ product FA (λ i → if q i (lookup xs i) then 1 else 0)
indicator-product FA {k = zero} q [] = refl
indicator-product FA {k = suc k} q (x ∷ xs) with q F.zero x
... | false = refl
... | true = trans (indicator-product FA (q ∘ F.suc) xs) (sym (N.*-identityˡ (product FA (λ i → if q (F.suc i) (lookup xs i) then 1 else 0))))

module Bound {A B : Set} (FA : Finite (P.setoid A)) (FB : Finite (P.setoid B))
  (k : ℕ) (q : Fin k → A → Bool) (f : Vec A k → B) (p : B → Bool) where

  product-cong : ∀ {j} {a b : Fin j → ℕ} → (∀ i → a i ≡ b i) → product FA a ≡ product FA b
  product-cong {zero} eq = refl
  product-cong {suc j} eq = cong₂ _*_ (eq F.zero) (product-cong (λ i → eq (F.suc i)))

  input-count : count (valid q) (Finite.elements (vectors≡ FA k)) ≡
    product FA (λ i → count (q i) (Finite.elements FA))
  input-count = trans (count-total (valid q) (Finite.elements (vectors≡ FA k)))
    (trans (Finite.sum-cong (vectors FA k) (indicator-product FA q))
      (trans (sum-product FA k (λ i x → if q i x then 1 else 0))
        (product-cong (λ i → sym (count-total (q i) (Finite.elements FA))))))

  image-bound : (∀ y → p y ≡ true → Σ (Vec A k) (λ xs → valid q xs ≡ true × f xs ≡ y)) →
    count p (Finite.elements FB) ≤ product FA (λ i → count (q i) (Finite.elements FA))
  image-bound covered = P.subst (count p (Finite.elements FB) ≤_) input-count
    (Map.restricted-image-bound (vectors≡ FA k) FB f (valid q) p (λ { refl → refl }) (λ { refl → refl }) covered)

-- Decide the image by searching the finite source enumeration.
module Enumerated {A B : Set} (FA : Finite (P.setoid A)) (FB : Finite (P.setoid B))
  (k : ℕ) (q : Fin k → A → Bool) (f : Vec A k → B) where
  import Data.Bool.Properties as BoolP
  open import Data.List.Relation.Unary.Any using (Any; any?; satisfied)
  open import Data.List.Membership.Propositional using (lose)
  open import Data.Empty using (⊥-elim)
  open import Relation.Nullary.Decidable using (Dec; yes; no; does; _×?_)
  open import Data.Product.Base using (_,_)
  source = vectors≡ FA k
  witness? : ∀ y → Dec (Any (λ xs → valid q xs ≡ true × f xs ≡ y) (Finite.elements source))
  witness? y = any? (λ xs → BoolP._≟_ (valid q xs) true ×? Finite._≟_ FB (f xs) y) (Finite.elements source)
  image : B → Bool
  image y = does (witness? y)
  covered : ∀ y → image y ≡ true → Σ (Vec A k) (λ xs → valid q xs ≡ true × f xs ≡ y)
  covered y eq with witness? y
  ... | yes hit = satisfied hit
  ... | no _ with () ← eq
  complete : ∀ xs → valid q xs ≡ true → image (f xs) ≡ true
  complete xs ok with witness? (f xs)
  ... | yes _ = refl
  ... | no miss = ⊥-elim (miss (lose (Finite.listed source xs) (ok , refl)))
  module Estimate = Bound FA FB k q f image
  cardinality : count image (Finite.elements FB) ≤ product FA (λ i → count (q i) (Finite.elements FA))
  cardinality = Estimate.image-bound covered
