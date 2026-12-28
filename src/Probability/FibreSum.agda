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
--   `group`               Σ_i Σ_j w i · r (f i) j = Σ_k push f w k · Σ_j r k j
--   `by-key`              Σ_i h (f i) = Σ_k #{i | f i = k} · h k
--   `product-table`       Σ_i Σ_j Σ_k a i k · b j k = Σ_k (Σ_i a i k) · (Σ_j b j k)
--   `join`                Σ_{f i = g j} u i · v j = Σ_k push f u k · push g v k
--   `join-pullback`       the same sum over the elements of a pullback
-- `join` is the join of two tables on a common key: summing each table by key
-- first gives the same total as testing every pair.
-- Up to `push-fold` this is `Algebra.FibreFold.push` for the additive monoid;
-- `fibre-cong` and `beck-chevalley` hold for every commutative monoid and come
-- from there. `regroup` and `projection` use distributivity.
--
-- For natural-number weights w i = |A i|, push f w j is the cardinality of
-- the left Kan extension of the family A along f between discrete categories,
-- the disjoint union of the A i with f i = j.
-- References: S. Mac Lane, Categories for the Working Mathematician, 2nd ed.,
-- §X.3 (pointwise Kan extensions); F. W. Lawvere, "Equality in hyperdoctrines
-- and comprehension schema as an adjoint functor", 1970 (the projection
-- formula, there Frobenius reciprocity, and the Beck condition); J. Gibbons,
-- F. Henglein, R. Hinze, N. Wu, "Relational algebra by way of adjunctions",
-- 2018, https://doi.org/10.1145/3236781 (joins by grouping on the key).
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.FibreSum {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Function.Base using (_∘_)
open import Function.Bundles using (mk⇔)
open import Relation.Nullary.Decidable using (does; does-⇔)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; ∑-distrib-+)
open import Probability.Weights R as W using (Weights; _≈ʷ_; I; I-decide; E-map; E-cong; E-pure; map; map-∘; bind-unit)
import Algebra.FibreFold +-commutativeMonoid as Fold
open import Algebra.FibreFold.Pullback public using (Pullback; module Pullback; transpose)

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

push-fold : ∀ (f : Fin n → Fin m) w → push f w ≈ʷ Fold.push f w
push-fold {n} f w j = sum-cong-≋ {n} (λ i → keep (does (f i ≟ j)) (w i))
  where
  keep : ∀ b x → [ b ] * x ≈ Fold.when b x
  keep true  x = *-identityˡ x
  keep false x = zeroˡ x

-- Weights that agree on the fibre over j have the same fibre sum at j.
fibre-cong : ∀ (f : Fin n → Fin m) {w v : Weights n} j → (∀ i → f i ≡ j → w i ≈ v i) → push f w j ≈ push f v j
fibre-cong f {w} {v} j e = trans (push-fold f w j) (trans (Fold.fibre-cong f j e) (sym (push-fold f v j)))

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
-- Double sums grouped by a key

-- Σ_i Σ_j u i · v j = (Σ u) · (Σ v).
sum-product : ∀ (u : Weights n) (v : Weights m) → sum (λ i → sum (λ j → u i * v j)) ≈ sum u * sum v
sum-product {n} u v = trans (sum-cong-≋ {n} (λ i → sym (*-distribˡ-sum (u i) v))) (sym (*-distribʳ-sum (sum v) u))

-- The inner sum depends on i only through the key f i.
group : ∀ (f : Fin n → Fin k) (w : Weights n) (r : Fin k → Weights m) →
  sum (λ i → sum (λ j → w i * r (f i) j)) ≈ sum (λ z → push f w z * sum (r z))
group {n} f w r = trans (sum-cong-≋ {n} (λ i → sym (*-distribˡ-sum (w i) (r (f i))))) (sym (regroup f w (λ z → sum (r z))))

by-key : ∀ (f : Fin n → Fin k) (h : Fin k → Carrier) →
  sum (h ∘ f) ≈ sum (λ z → sum (λ i → [ does (f i ≟ z) ]) * h z)
by-key {n} {k} f h = trans (sum-cong-≋ {n} (λ _ → sym (*-identityˡ _))) (trans (sym (regroup f (λ _ → 1#) h))
  (sum-cong-≋ {k} (λ _ → *-congʳ (sum-cong-≋ {n} (λ _ → *-identityʳ _)))))

product-table : ∀ (a : Fin n → Weights k) (b : Fin m → Weights k) →
  sum (λ i → sum (λ j → sum (λ z → a i z * b j z))) ≈ sum (λ z → sum (λ i → a i z) * sum (λ j → b j z))
product-table {n} {k} {m} a b = trans (sum-cong-≋ {n} (λ i → ∑-comm (λ j z → a i z * b j z)))
  (trans (∑-comm (λ i z → sum (λ j → a i z * b j z))) (sum-cong-≋ {k} (λ z → sum-product (λ i → a i z) (λ j → b j z))))

join : ∀ (f : Fin n → Fin k) (g : Fin m → Fin k) u v →
  sum (λ i → sum (λ j → [ does (f i ≟ g j) ] * (u i * v j))) ≈ sum (λ z → push f u z * push g v z)
join {n} {k} {m} f g u v = trans (sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → move i j))) (group f u (λ z j → [ does (g j ≟ z) ] * v j))
  where
  move : ∀ i j → [ does (f i ≟ g j) ] * (u i * v j) ≈ u i * ([ does (g j ≟ f i) ] * v j)
  move i j = trans (x∙yz≈y∙xz _ _ _) (*-congˡ (*-congʳ (reflexive ([]-sym (f i) (g j)))))

------------------------------------------------------------------------
-- Base change

module _ {n m k l} {p : Fin l → Fin n} {q : Fin l → Fin m} {f : Fin n → Fin k} {g : Fin m → Fin k}
         (P : Pullback p q f g) where

  beck-chevalley : ∀ w → push q (w ∘ p) ≈ʷ push f w ∘ g
  beck-chevalley w y = trans (push-fold q (w ∘ p) y) (trans (Fold.beck-chevalley P w y) (sym (push-fold f w (g y))))

  join-pullback : ∀ (u : Weights n) (v : Weights m) →
    sum (λ t → u (p t) * v (q t)) ≈ sum (λ z → push f u z * push g v z)
  join-pullback u v = trans (sym (regroup q (u ∘ p) v))
    (trans (sum-cong-≋ {m} (λ y → trans (*-congʳ (beck-chevalley u y)) (*-comm _ _)))
    (trans (sym (regroup g v (push f u))) (sum-cong-≋ {k} (λ _ → *-comm _ _))))

-- The number of t over (x , y) is 1 if f x = g y, and 0 otherwise.
over : ∀ {n m k l} {p : Fin l → Fin n} {q : Fin l → Fin m} {f : Fin n → Fin k} {g : Fin m → Fin k} → Pullback p q f g →
  ∀ x y → push p (λ t → [ does (q t ≟ y) ]) x ≈ [ does (f x ≟ g y) ]
over {f = f} {g} P x y = trans (beck-chevalley (transpose P) (λ z → [ does (z ≟ y) ]) x)
  (trans (push-point g y (f x)) (reflexive ([]-sym (g y) (f x))))
