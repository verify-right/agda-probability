{-# OPTIONS --safe --without-K #-}
-- Fibre sums: pushing weights forward along a map of finite sets.
--
-- For f : Fin n → Fin m and weights w on Fin n, over a commutative semiring,
--   push f w j = Σ_{i : f i = j} w i.
-- This is `Probability.Weights.map` written with a decided equality
-- (`push-map`), so its laws follow from the matrix laws there:
--   `push-id`, `push-∘`   push is functorial
--   `regroup`             Σ_j push f w j · g j = Σ_i w i · g (f i)
--   `push-total`          Σ_j push f w j = Σ_i w i
--   `fibre-cong`          push f w j depends only on w over j
--   `projection`          push f (f*a · w) = a · push f w
--   `beck-chevalley`      push q (p*w) = g* (push f w) for a pullback square
--                             P --q--> Y
--                           p |        | g
--                             X --f--> Z
-- where f*a = a ∘ f. The pullback is given by its elements (`Pullback`).
--
-- For natural-number weights w i = |A i|, push f w j is the cardinality of
-- the left Kan extension of the family A along f between discrete categories,
-- the disjoint union of the A i with f i = j.
-- References: S. Mac Lane, Categories for the Working Mathematician, 2nd ed.,
-- §X.3 (pointwise Kan extensions); F. W. Lawvere, "Equality in hyperdoctrines
-- and comprehension schema as an adjoint functor", 1970 (the projection
-- formula, there Frobenius reciprocity, and the Beck condition).
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.FibreSum {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Function.Bundles using (mk⇔)
open import Relation.Nullary.Decidable using (does; yes; no; does-⇔)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; sum-replicate-zero; *-distribˡ-sum; ∑-distrib-+)
open import Probability.Weights R as W using (Weights; _≈ʷ_; I; I-decide; E-map; E-cong; E-pure; map; map-∘; bind-unit)

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

I-[] : ∀ {n} (i j : Fin n) → I i j ≡ [ does (i ≟ j) ]
I-[] i j = E.trans (I-decide i j) (indicator-[] (does (i ≟ j)))
  where
  indicator-[] : ∀ b → W.indicator b ≡ [ b ]
  indicator-[] true = E.refl
  indicator-[] false = E.refl

private variable
  n m k : ℕ

push : (Fin n → Fin m) → Weights n → Weights m
push f w j = sum (λ i → [ does (f i ≟ j) ] * w i)

push-map : ∀ (f : Fin n → Fin m) w → push f w ≈ʷ map f w
push-map {n} f w j = sum-cong-≋ {n} (λ i → trans (*-comm _ _) (*-congˡ (reflexive (E.sym (I-[] (f i) j)))))

-- Weights that agree on the fibre over j have the same fibre sum at j.
fibre-cong : ∀ (f : Fin n → Fin m) {w v : Weights n} j → (∀ i → f i ≡ j → w i ≈ v i) → push f w j ≈ push f v j
fibre-cong {n} f {w} {v} j e = sum-cong-≋ {n} term
  where
  term : ∀ i → [ does (f i ≟ j) ] * w i ≈ [ does (f i ≟ j) ] * v i
  term i with f i ≟ j
  ... | yes fi≡j = *-congˡ (e i fi≡j)
  ... | no _ = trans (zeroˡ _) (sym (zeroˡ _))

push-cong : ∀ (f : Fin n → Fin m) {w v} → w ≈ʷ v → push f w ≈ʷ push f v
push-cong f e j = fibre-cong f j (λ i _ → e i)

push-+ : ∀ (f : Fin n → Fin m) w v → push f (λ i → w i + v i) ≈ʷ (λ j → push f w j + push f v j)
push-+ {n} f w v j = trans (sum-cong-≋ {n} (λ i → distribˡ _ (w i) (v i))) (∑-distrib-+ {n} _ _)

push-* : ∀ (f : Fin n → Fin m) r w → push f (λ i → r * w i) ≈ʷ (λ j → r * push f w j)
push-* {n} f r w j = trans (sum-cong-≋ {n} (λ i → trans (sym (*-assoc _ _ _)) (trans (*-congʳ (*-comm _ _)) (*-assoc _ _ _))))
  (sym (*-distribˡ-sum {n} r _))

-- Σ_j [a = j] · g j = g a.
point : ∀ (a : Fin n) (g : Fin n → Carrier) → sum (λ j → [ does (a ≟ j) ] * g j) ≈ g a
point {n} a g = trans (sum-cong-≋ {n} (λ j → *-congʳ (reflexive (E.sym (I-[] a j))))) (E-pure a g)

[]-sym : ∀ (i j : Fin n) → [ does (i ≟ j) ] ≡ [ does (j ≟ i) ]
[]-sym i j = E.cong [_] (does-⇔ (mk⇔ E.sym E.sym) (i ≟ j) (j ≟ i))

-- Σ_i [i = a] · g i = g a and Σ_i g i · [i = a] = g a.
pointˡ : ∀ (a : Fin n) (g : Fin n → Carrier) → sum (λ i → [ does (i ≟ a) ] * g i) ≈ g a
pointˡ {n} a g = trans (sum-cong-≋ {n} (λ i → *-congʳ (reflexive ([]-sym i a)))) (point a g)

pointʳ : ∀ (a : Fin n) (g : Fin n → Carrier) → sum (λ i → g i * [ does (i ≟ a) ]) ≈ g a
pointʳ {n} a g = trans (sum-cong-≋ {n} (λ i → *-comm _ _)) (pointˡ a g)

-- Σ_j [a = j] = 1.
point-total : ∀ (a : Fin n) → sum (λ j → [ does (a ≟ j) ]) ≈ 1#
point-total {n} a = trans (sum-cong-≋ {n} (λ j → sym (*-identityʳ _))) (point a (λ _ → 1#))

-- The point mass at i goes to the point mass at f i.
push-point : ∀ (f : Fin n → Fin m) i → push f (λ t → [ does (t ≟ i) ]) ≈ʷ (λ j → [ does (f i ≟ j) ])
push-point f i j = pointʳ i (λ t → [ does (f t ≟ j) ])

------------------------------------------------------------------------
-- Functoriality

push-id : ∀ (w : Weights n) → push (λ i → i) w ≈ʷ w
push-id w j = trans (push-map (λ i → i) w j) (bind-unit w j)

push-∘ : ∀ (f : Fin n → Fin m) (g : Fin m → Fin k) w → push g (push f w) ≈ʷ push (g ∘ f) w
push-∘ f g w j = trans (push-cong g (push-map f w) j)
  (trans (push-map g (map f w) j) (trans (map-∘ f g w j) (sym (push-map (g ∘ f) w j))))

------------------------------------------------------------------------
-- Change of variables

regroup : ∀ (f : Fin n → Fin m) w g → sum (λ j → push f w j * g j) ≈ sum (λ i → w i * g (f i))
regroup f w g = trans (E-cong (push-map f w) (λ _ → refl)) (E-map f w g)

push-total : ∀ (f : Fin n → Fin m) w → sum (push f w) ≈ sum w
push-total {n} {m} f w = trans (sum-cong-≋ {m} (λ _ → sym (*-identityʳ _)))
  (trans (regroup f w (λ _ → 1#)) (sum-cong-≋ {n} (λ _ → *-identityʳ _)))

-- Weights that depend only on the image come out of the fibre sum.
projection : ∀ (f : Fin n → Fin m) (a : Fin m → Carrier) (w : Weights n) → push f (λ i → a (f i) * w i) ≈ʷ (λ j → a j * push f w j)
projection f a w j = trans (fibre-cong f j (λ i e → *-congʳ (reflexive (E.cong a e)))) (push-* f (a j) w j)

------------------------------------------------------------------------
-- Base change

record Pullback {n m k l} (p : Fin l → Fin n) (q : Fin l → Fin m)
                (f : Fin n → Fin k) (g : Fin m → Fin k) : Set where
  field
    commutes : ∀ t → f (p t) ≡ g (q t)
    lift     : ∀ x y → f x ≡ g y → Σ (Fin l) λ t → p t ≡ x × q t ≡ y
    unique   : ∀ {s t} → p s ≡ p t → q s ≡ q t → s ≡ t

module _ {n m k l} {p : Fin l → Fin n} {q : Fin l → Fin m} {f : Fin n → Fin k} {g : Fin m → Fin k}
         (P : Pullback p q f g) where
  open Pullback P

  -- The number of t over (x , y) is 1 if f x = g y, and 0 otherwise.
  over : ∀ x y → push p (λ t → [ does (q t ≟ y) ]) x ≈ [ does (f x ≟ g y) ]
  over x y with f x ≟ g y
  ... | yes e with lift x y e
  ...   | s , E.refl , E.refl = trans (sum-cong-≋ {l} only-s) (point s (λ _ → 1#))
    where
    only-s : ∀ t → [ does (p t ≟ p s) ] * [ does (q t ≟ q s) ] ≈ [ does (s ≟ t) ] * 1#
    only-s t with p t ≟ p s | q t ≟ q s | s ≟ t
    ... | yes _  | yes _  | yes _ = refl
    ... | yes e₁ | yes e₂ | no s≢t = ⊥-elim (s≢t (E.sym (unique e₁ e₂)))
    ... | yes _  | no ≢   | yes E.refl = ⊥-elim (≢ E.refl)
    ... | yes _  | no _   | no _ = trans (zeroʳ _) (sym (zeroˡ _))
    ... | no ≢   | _      | yes E.refl = ⊥-elim (≢ E.refl)
    ... | no _   | _      | no _ = trans (zeroˡ _) (sym (zeroˡ _))
  over x y | no ≢ = trans (sum-cong-≋ {l} none) (sum-replicate-zero l)
    where
    none : ∀ t → [ does (p t ≟ x) ] * [ does (q t ≟ y) ] ≈ 0#
    none t with p t ≟ x | q t ≟ y
    ... | yes E.refl | yes E.refl = ⊥-elim (≢ (commutes t))
    ... | yes _ | no _ = zeroʳ _
    ... | no _  | _ = zeroˡ _

  beck-chevalley : ∀ w → push q (w ∘ p) ≈ʷ push f w ∘ g
  beck-chevalley w y = trans (sym (regroup p (λ t → [ does (q t ≟ y) ]) w))
    (sum-cong-≋ {n} (λ x → *-congʳ (over x y)))
