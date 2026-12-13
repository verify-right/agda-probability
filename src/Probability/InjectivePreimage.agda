{-# OPTIONS --safe --without-K #-}
-- Preimages under a map that is injective on a subset.
--
-- Let A and B be finite sets (propositional equality), f : A → B, and q a
-- predicate on A such that f is injective on {a : q a}. Then for every
-- predicate p on B,
--   #{a : q a ∧ p (f a)} ≤ #{b : p b}                    (`preimage-bound`).
-- Proof: Σ_a [q a ∧ p (f a)] = Σ_b [p b]·#{a : q a ∧ f a = b} by change of
-- variables, and each restricted fibre has at most one element
-- (`fibre-≤`). For a uniform A-valued variable conditioned on q this
-- reads Pr[p (f a) | q a] ≤ #{b : p b}/#{a : q a}.
-- `Finite.Map.Injective` treats maps injective on all of A;
-- `Finite.Map.restricted-image-bound` is the bound in the other direction.
module Probability.InjectivePreimage where

open import Probability.Finite using (Finite; total-swap; total-mono; total-zero)
open import Probability.FixedWeight using (count; count-total; total; total-cong; count-++; count-map; count-none)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Nat.Base as ℕ using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
open import Data.List.Membership.Propositional using (find)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_; yes; no; does)
open import Relation.Nullary.Decidable using (dec-true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; setoid)

-- Counting is monotone under implication of predicates.
count-mono : ∀ {A : Set} {P Q : A → Bool} → (∀ x → P x ≡ true → Q x ≡ true) → ∀ xs → count P xs ≤ count Q xs
count-mono {P = P} {Q} imp [] = z≤n
count-mono {P = P} {Q} imp (x ∷ xs) with P x in eq
... | false = NP.≤-trans (count-mono imp xs) (NP.m≤n+m (count Q xs) (if Q x then 1 else 0))
... | true rewrite imp x eq = s≤s (count-mono imp xs)

count-absent : ∀ {A : Set} (P : A → Bool) xs → ¬ Any (λ x → P x ≡ true) xs → count P xs ≡ 0
count-absent P [] _ = refl
count-absent P (x ∷ xs) none with P x in eq
... | true = Data.Empty.⊥-elim (none (here eq))
  where import Data.Empty
... | false = count-absent P xs (λ h → none (there h))

module _ {A B : Set} (FA : Finite (setoid A)) (FB : Finite (setoid B)) (f : A → B) (q : A → Bool)
  (injective : ∀ {a a′} → q a ≡ true → q a′ ≡ true → f a ≡ f a′ → a ≡ a′) where

  private
    module FA = Finite FA
    module FB = Finite FB

  hit : B → A → Bool
  hit b a = q a ∧ does (f a FB.≟ b)

  private
    split : ∀ b a → hit b a ≡ true → q a ≡ true × f a ≡ b
    split b a h with q a | f a FB.≟ b
    ... | true | yes e = refl , e

  -- At most one a with q a has image b.
  fibre-≤ : ∀ b → count (hit b) FA.elements ≤ 1
  fibre-≤ b with any? (λ a → hit b a BP.≟ true) FA.elements
  ... | no none = NP.≤-trans (NP.≤-reflexive (count-absent (hit b) FA.elements none)) z≤n
  ... | yes found with find found
  ...   | a₀ , _ , h₀ = NP.≤-trans (count-mono same FA.elements) (NP.≤-reflexive (FA.once a₀))
    where
    same : ∀ a → hit b a ≡ true → does (a₀ FA.≟ a) ≡ true
    same a h with split b a₀ h₀ | split b a h
    ... | q₀ , e₀ | q₁ , e₁ = dec-true (a₀ FA.≟ a) (injective q₀ q₁ (trans e₀ (sym e₁)))

  preimage-bound : ∀ (p : B → Bool) → count (λ a → q a ∧ p (f a)) FA.elements ≤ count p FB.elements
  preimage-bound p = NP.≤-trans (NP.≤-reflexive (trans (count-total (λ a → q a ∧ p (f a)) FA.elements)
      (trans (total-cong point FA.elements) (total-swap (λ a b → if hit b a ∧ p b then 1 else 0) FA.elements FB.elements))))
    (NP.≤-trans (total-mono inner FB.elements) (NP.≤-reflexive (sym (count-total p FB.elements))))
    where
    gate : ∀ a b → (if hit b a ∧ p b then 1 else 0) ≡ (if q a then (if does (f a FB.≟ b) then (if p b then 1 else 0) else 0) else 0)
    gate a b with q a | f a FB.≟ b
    ... | false | _ = refl
    ... | true | yes _ = refl
    ... | true | no _ = refl
    point : ∀ a → (if q a ∧ p (f a) then 1 else 0) ≡ total (λ b → if hit b a ∧ p b then 1 else 0) FB.elements
    point a = trans (case (q a)) (sym (total-cong (gate a) FB.elements))
      where
      case : ∀ c → (if c ∧ p (f a) then 1 else 0)
        ≡ total (λ b → if c then (if does (f a FB.≟ b) then (if p b then 1 else 0) else 0) else 0) FB.elements
      case false = sym (total-zero FB.elements)
      case true = sym (FB.pick (λ b → if p b then 1 else 0) (λ { refl → refl }) (f a))
    inner : ∀ b → total (λ a → if hit b a ∧ p b then 1 else 0) FA.elements ≤ (if p b then 1 else 0)
    inner b with p b
    ... | false = NP.≤-reflexive (trans (total-cong (λ a → cong (λ c → if c then 1 else 0) (BP.∧-zeroʳ (hit b a))) FA.elements)
          (total-zero FA.elements))
    ... | true = NP.≤-trans (NP.≤-reflexive (trans (total-cong (λ a → cong (λ c → if c then 1 else 0) (BP.∧-identityʳ (hit b a))) FA.elements)
          (sym (count-total (hit b) FA.elements)))) (fibre-≤ b)

-- Counts over a product list multiply: for independent uniform a and b
-- the probability of P a ∧ Q b is the product of the two probabilities.
pairs : ∀ {A B : Set} → List A → List B → List (A × B)
pairs [] ys = []
pairs (x ∷ xs) ys = Data.List.Base.map (x ,_) ys Data.List.Base.++ pairs xs ys
  where import Data.List.Base

count-pairs : ∀ {A B : Set} (P : A → Bool) (Q : B → Bool) xs ys →
  count (λ { (a , b) → P a ∧ Q b }) (pairs xs ys) ≡ count P xs ℕ.* count Q ys
count-pairs P Q [] ys = refl
count-pairs P Q (x ∷ xs) ys = trans (count-++ (λ { (a , b) → P a ∧ Q b }) (Data.List.Base.map (x ,_) ys) (pairs xs ys))
  (trans (cong₂ ℕ._+_ (trans (count-map (λ { (a , b) → P a ∧ Q b }) (x ,_) ys) (row (P x))) (count-pairs P Q xs ys))
    (sym (NP.*-distribʳ-+ (count Q ys) (if P x then 1 else 0) (count P xs))))
  where
  import Data.List.Base
  row : ∀ c → count (λ b → c ∧ Q b) ys ≡ (if c then 1 else 0) ℕ.* count Q ys
  row false = trans (count-none (λ b → false ∧ Q b) (λ _ → refl) ys) refl
  row true = sym (NP.+-identityʳ (count Q ys))

-- Counts over a product list as iterated counts.
count-pairs-left : ∀ {A B : Set} (R : A × B → Bool) xs ys →
  count R (pairs xs ys) ≡ total (λ x → count (λ y → R (x , y)) ys) xs
count-pairs-left R [] ys = refl
count-pairs-left R (x ∷ xs) ys = trans (count-++ R (Data.List.Base.map (x ,_) ys) (pairs xs ys))
  (cong₂ ℕ._+_ (count-map R (x ,_) ys) (count-pairs-left R xs ys))
  where import Data.List.Base

count-pairs-right : ∀ {A B : Set} (R : A × B → Bool) xs ys →
  count R (pairs xs ys) ≡ total (λ y → count (λ x → R (x , y)) xs) ys
count-pairs-right R xs ys = trans (count-pairs-left R xs ys)
  (trans (total-cong (λ x → count-total (λ y → R (x , y)) ys) xs)
  (trans (total-swap (λ x y → if R (x , y) then 1 else 0) xs ys)
    (total-cong (λ y → sym (count-total (λ x → R (x , y)) xs)) ys)))
