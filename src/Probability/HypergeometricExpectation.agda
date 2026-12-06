{-# OPTIONS --safe --without-K #-}
-- Relate a finite law with the hypergeometric histogram to reciprocal moments.
-- Filmus, O'Donnell and Wu, Lemma 3: https://arxiv.org/abs/1809.03546
module Probability.HypergeometricExpectation where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_)
open import Data.Fin.Base as F using (Fin; zero; suc; toℕ)
open import Data.Rational.Base as Q using (ℚ; 1/_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (choose)
open import Probability.Rational using (ofℕ; Distribution; weights; E; sum; sum-cong-≋; *-distribˡ-sum)
open import Probability.HypergeometricInverse using (upTo; reciprocal; shell-positive; inverse-moment-upper-valid)

private
  shift : ∀ (f : ℕ → ℚ) r → upTo f (suc r) ≡ f zero Q.+ upTo (λ j → f (suc j)) r
  shift f zero = refl
  shift f (suc r) = trans (cong (Q._+ f (suc (suc r))) (shift f r))
    (QP.+-assoc (f zero) (upTo (λ j → f (suc j)) r) (f (suc (suc r))))

  fin-sum : ∀ r (f : ℕ → ℚ) → sum {suc r} (λ i → f (toℕ i)) ≡ upTo f r
  fin-sum zero f = QP.+-identityʳ (f zero)
  fin-sum (suc r) f = trans (cong (f zero Q.+_) (fin-sum r (λ j → f (suc j)))) (sym (shift f r))

-- If the weights of an existing finite distribution have the overlap
-- histogram, its expectation is the normalized histogram sum.
expectation : ∀ a b r (valid : r ≤ a + b) (d : Distribution (suc r)) →
  let h = 1/_ (ofℕ (choose (a + b) r)) {{QP.pos⇒nonZero (ofℕ (choose (a + b) r)) {{shell-positive (a + b) r valid}}}}
  in (∀ j → weights d j ≡ h Q.* (ofℕ (choose a (toℕ j)) Q.* ofℕ (choose b (r ∸ toℕ j)))) →
  E (weights d) (λ j → reciprocal (toℕ j)) ≡
  h Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r
expectation a b r valid d law = trans (sum-cong-≋ {suc r} (λ j →
  trans (cong (Q._* reciprocal (toℕ j)) (law j)) (reorder h (c j) (z j) (reciprocal (toℕ j)))))
  (trans (sym (*-distribˡ-sum {suc r} h (λ j → f (toℕ j)))) (cong (h Q.*_) (fin-sum r f)))
  where
  h = 1/_ (ofℕ (choose (a + b) r)) {{QP.pos⇒nonZero (ofℕ (choose (a + b) r)) {{shell-positive (a + b) r valid}}}}
  c = λ j → ofℕ (choose a (toℕ j))
  z = λ j → ofℕ (choose b (r ∸ toℕ j))
  f = λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))
  reorder : ∀ h c z v → (h Q.* (c Q.* z)) Q.* v ≡ h Q.* (c Q.* v Q.* z)
  reorder = solve-∀

upper : ∀ a b r (valid : r ≤ a + b) (d : Distribution (suc r)) →
  let h = 1/_ (ofℕ (choose (a + b) r)) {{QP.pos⇒nonZero (ofℕ (choose (a + b) r)) {{shell-positive (a + b) r valid}}}}
  in (∀ j → weights d j ≡ h Q.* (ofℕ (choose a (toℕ j)) Q.* ofℕ (choose b (r ∸ toℕ j)))) →
  E (weights d) (λ j → reciprocal (toℕ j)) Q.≤
  ofℕ (suc (a + b)) Q.* reciprocal r Q.* reciprocal a
upper a b r valid d law = subst (Q._≤ _) (sym (expectation a b r valid d law)) (inverse-moment-upper-valid a b r valid)

-- The overlap counts in the six two-subsets of four positions are 1,4,1.
module Example where
  open import Data.Integer.Base using (+_)
  open import Data.Rational.Base using (_/_)
  open import Data.Nat.Base using (z≤n; s≤s)
  import Data.Fin.Base as I

  mass : Fin 3 → ℚ
  mass I.zero = + 1 / 6
  mass (I.suc I.zero) = + 2 / 3
  mass (I.suc (I.suc I.zero)) = + 1 / 6

  distribution : Distribution 3
  distribution = record
    { weights = mass
    ; nonneg = nonnegative
    ; normalized = refl }
    where
    nonnegative : ∀ i → Q.0ℚ Q.≤ mass i
    nonnegative I.zero = QP.nonNegative⁻¹ _
    nonnegative (I.suc I.zero) = QP.nonNegative⁻¹ _
    nonnegative (I.suc (I.suc I.zero)) = QP.nonNegative⁻¹ _

  histogram : ∀ j → mass j ≡ (1/_ (ofℕ (choose 4 2)) {{QP.pos⇒nonZero (ofℕ (choose 4 2)) {{shell-positive 4 2 (s≤s (s≤s z≤n))}}}}) Q.*
    (ofℕ (choose 2 (toℕ j)) Q.* ofℕ (choose 2 (2 ∸ toℕ j)))
  histogram I.zero = refl
  histogram (I.suc I.zero) = refl
  histogram (I.suc (I.suc I.zero)) = refl

  checked-expectation : E (weights distribution) (λ j → reciprocal (toℕ j)) ≡ + 5 / 9
  checked-expectation = refl

  checked-bound : E (weights distribution) (λ j → reciprocal (toℕ j)) Q.≤ ofℕ 5 Q.* reciprocal 2 Q.* reciprocal 2
  checked-bound = upper 2 2 2 (s≤s (s≤s z≤n)) distribution histogram
