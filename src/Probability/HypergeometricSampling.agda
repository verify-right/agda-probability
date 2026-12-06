{-# OPTIONS --safe --without-K #-}
-- The overlap law of a uniformly sampled fixed-weight binary word.
-- Inverse-moment bound: Filmus, O'Donnell and Wu, Lemma 3,
-- https://arxiv.org/abs/1809.03546.
module Probability.HypergeometricSampling where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Rational.Base as Q using (ℚ; 1/_; nonNegative)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; weight; zeros; vectors; count; Event; choose; upto; overlap-count; overlap-vandermonde)
open import Probability.Rational using (ofℕ; ofℕ-nonneg; Distribution; weights; E; sum; sum-cong-≋; *-distribˡ-sum)
open import Probability.HypergeometricInverse using (ofℕ-add; ofℕ-mul; upTo; reciprocal; reciprocal-binomial; inverse-binomial-histogram; shell-positive)
import Probability.HypergeometricMoments as HM
import Data.Nat.Properties as NP
open import Probability.HypergeometricExpectation using (fin-sum; upper)
open import Probability.WordMoments using (weight-zeros)

module Sample {n : ℕ} (A : Vector n) (r : ℕ) (valid : r ≤ n) where
  valid′ : r ≤ weight A + zeros A
  valid′ = subst (r ≤_) (sym (weight-zeros A)) valid
  total-count = choose (weight A + zeros A) r
  positive = shell-positive (weight A + zeros A) r valid′
  nz = QP.pos⇒nonZero (ofℕ total-count) {{positive}}
  inverse = 1/_ (ofℕ total-count) {{nz}}
  raw : ℕ → ℕ
  raw j = count (Event A r j) (vectors n)
  mass : Fin (suc r) → ℚ
  mass j = inverse Q.* ofℕ (raw (toℕ j))

  raw-entry : ∀ (j : Fin (suc r)) → raw (toℕ j) ≡
    choose (weight A) (toℕ j) * choose (zeros A) (r ∸ toℕ j)
  raw-entry j = overlap-count A r (toℕ j) (FP.toℕ≤pred[n] j)

  histogram : ∀ j → mass j ≡ inverse Q.*
    (ofℕ (choose (weight A) (toℕ j)) Q.* ofℕ (choose (zeros A) (r ∸ toℕ j)))
  histogram j = cong (inverse Q.*_) (trans (cong ofℕ (raw-entry j)) (ofℕ-mul (choose (weight A) (toℕ j)) (choose (zeros A) (r ∸ toℕ j))))

  nonnegative : ∀ j → Q.0ℚ Q.≤ mass j
  nonnegative j = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg inverse
    {{QP.pos⇒nonNeg inverse {{QP.1/pos⇒pos (ofℕ total-count) {{positive}}}}}}
    (ofℕ (raw (toℕ j))) {{nonNegative (ofℕ-nonneg (raw (toℕ j)))}}}}

  nat-to-rational : ∀ (f : ℕ → ℕ) t → upTo (λ j → ofℕ (f j)) t ≡ ofℕ (upto f t)
  nat-to-rational f zero = refl
  nat-to-rational f (suc t) = trans (cong (Q._+ ofℕ (f (suc t))) (nat-to-rational f t)) (sym (ofℕ-add (upto f t) (f (suc t))))

  normalized-sum : sum {suc r} mass ≡ Q.1ℚ
  normalized-sum = trans (sym (*-distribˡ-sum {suc r} inverse (λ j → ofℕ (raw (toℕ j)))))
    (trans (cong (inverse Q.*_) (trans (sum-cong-≋ {suc r} (λ j → cong ofℕ (raw-entry j)))
      (trans (fin-sum r (λ j → ofℕ (h j))) (trans (nat-to-rational h r) (cong ofℕ (trans (overlap-vandermonde A r) (cong (λ z → choose z r) (sym (weight-zeros A)))))))))
      (QP.*-inverseˡ (ofℕ total-count) {{nz}}))
    where h = λ j → choose (weight A) j * choose (zeros A) (r ∸ j)

  distribution : Distribution (suc r)
  distribution = record { weights = mass; nonneg = nonnegative; normalized = norm }
    where
    norm = trans (sum-cong-≋ {suc r} (λ j → QP.*-identityʳ (mass j))) normalized-sum

  -- Every rational function of the overlap can use the same normalized histogram.
  expectation : ∀ (f : ℕ → ℚ) → E (weights distribution) (λ j → f (toℕ j)) ≡
    inverse Q.* upTo (λ j → ofℕ (raw j) Q.* f j) r
  expectation f = trans (sum-cong-≋ {suc r} (λ j → rearrange inverse (ofℕ (raw (toℕ j))) (f (toℕ j))))
    (trans (sym (*-distribˡ-sum {suc r} inverse (λ j → ofℕ (raw (toℕ j)) Q.* f (toℕ j))))
      (cong (inverse Q.*_) (fin-sum r (λ j → ofℕ (raw j) Q.* f j))))
    where
    rearrange : ∀ a b c → (a Q.* b) Q.* c ≡ a Q.* (b Q.* c)
    rearrange = solve-∀

  inverse-bound : E (weights distribution) (λ j → reciprocal (toℕ j)) Q.≤
    ofℕ (suc n) Q.* reciprocal r Q.* reciprocal (weight A)
  inverse-bound = subst (λ z → E (weights distribution) (λ j → reciprocal (toℕ j)) Q.≤ ofℕ (suc z) Q.* reciprocal r Q.* reciprocal (weight A))
    (weight-zeros A) (upper (weight A) (zeros A) r valid′ distribution histogram)

  upTo-cong-bounded : ∀ {f g : ℕ → ℚ} q → (∀ j → j ≤ q → f j ≡ g j) → upTo f q ≡ upTo g q
  upTo-cong-bounded zero eq = eq zero Data.Nat.Base.z≤n
  upTo-cong-bounded (suc q) eq = cong₂ Q._+_
    (upTo-cong-bounded q (λ j le → eq j (NP.m≤n⇒m≤1+n le))) (eq (suc q) NP.≤-refl)
    where open import Relation.Binary.PropositionalEquality using (cong₂)

  binomial-expectation : ∀ t → E (weights distribution) (λ j → reciprocal-binomial t (toℕ j)) ≡
    inverse Q.* upTo (λ j → ofℕ (choose (weight A) j) Q.* reciprocal-binomial t j Q.* ofℕ (choose (zeros A) (r ∸ j))) r
  binomial-expectation t = trans (expectation (reciprocal-binomial t))
    (cong (inverse Q.*_) (upTo-cong-bounded r point))
    where
    rearrange : ∀ x y z → (x Q.* y) Q.* z ≡ x Q.* z Q.* y
    rearrange = solve-∀
    point : ∀ j → j ≤ r → ofℕ (raw j) Q.* reciprocal-binomial t j ≡
      ofℕ (choose (weight A) j) Q.* reciprocal-binomial t j Q.* ofℕ (choose (zeros A) (r ∸ j))
    point j le = trans (cong (Q._* reciprocal-binomial t j) (cong ofℕ (overlap-count A r j le)))
      (trans (cong (Q._* reciprocal-binomial t j) (ofℕ-mul (choose (weight A) j) (choose (zeros A) (r ∸ j))))
        (rearrange (ofℕ (choose (weight A) j)) (ofℕ (choose (zeros A) (r ∸ j))) (reciprocal-binomial t j)))

  -- A normalized, division-free identity for every reciprocal binomial moment.
  inverse-binomial-moment : ∀ t →
    let p = λ j → choose (t + weight A) j * choose (zeros A) ((t + r) ∸ j)
    in inverse Q.* ofℕ (HM.prefix p t) Q.+
       ofℕ (choose (t + weight A) t) Q.* E (weights distribution) (λ j → reciprocal-binomial t (toℕ j)) ≡
       inverse Q.* ofℕ (choose ((t + weight A) + zeros A) (t + r))
  inverse-binomial-moment t = trans (cong (λ z → inverse Q.* ofℕ (HM.prefix p t) Q.+ k Q.* z) (binomial-expectation t))
    (trans (sym (rearrange inverse (ofℕ (HM.prefix p t)) k h))
      (cong (inverse Q.*_) (inverse-binomial-histogram (weight A) (zeros A) t r)))
    where
    p = λ j → choose (t + weight A) j * choose (zeros A) ((t + r) ∸ j)
    k = ofℕ (choose (t + weight A) t)
    h = upTo (λ j → ofℕ (choose (weight A) j) Q.* reciprocal-binomial t j Q.* ofℕ (choose (zeros A) (r ∸ j))) r
    rearrange : ∀ a b c d → a Q.* (b Q.+ c Q.* d) ≡ a Q.* b Q.+ c Q.* (a Q.* d)
    rearrange = solve-∀

-- Normalize the existing exact binomial-moment count for the sampled overlap.
module BinomialMoment {n : ℕ} (A : Vector n) (k s : ℕ) (valid : k + s ≤ n) where
  module D = Sample A (k + s) valid

  moment : E (weights D.distribution) (λ j → ofℕ (choose (toℕ j) k)) ≡
    D.inverse Q.* ofℕ (choose (weight A) k * choose ((weight A ∸ k) + zeros A) s)
  moment = trans (D.expectation (λ j → ofℕ (choose j k)))
    (cong (D.inverse Q.*_) (trans (D.upTo-cong-bounded (k + s) point)
      (trans (D.nat-to-rational terms (k + s)) (cong ofℕ (HM.binomial-histogram (weight A) (zeros A) k s)))))
    where
    terms = λ j → choose j k * (choose (weight A) j * choose (zeros A) ((k + s) ∸ j))
    point : ∀ j → j ≤ k + s → ofℕ (D.raw j) Q.* ofℕ (choose j k) ≡ ofℕ (terms j)
    point j le = trans (cong (Q._* ofℕ (choose j k)) (cong ofℕ (overlap-count A (k + s) j le)))
      (trans (QP.*-comm (ofℕ (choose (weight A) j * choose (zeros A) ((k + s) ∸ j))) (ofℕ (choose j k)))
        (sym (ofℕ-mul (choose j k) (choose (weight A) j * choose (zeros A) ((k + s) ∸ j)))))

module Example where
  open import Data.Bool.Base using (true; false)
  open import Data.Nat.Base using (z≤n; s≤s)
  open import Data.Integer.Base using (+_)
  open import Data.Rational.Base using (_/_)
  open import Probability.FixedWeight using (cons)
  import Data.Fin.Base as F

  A : Vector 4
  A = cons true (cons true (cons false (cons false (λ ()))))
  module S = Sample A 2 (s≤s (s≤s z≤n))
  zero-overlap : S.mass F.zero ≡ + 1 / 6
  zero-overlap = refl
  one-overlap : S.mass (F.suc F.zero) ≡ + 2 / 3
  one-overlap = refl
  two-overlap : S.mass (F.suc (F.suc F.zero)) ≡ + 1 / 6
  two-overlap = refl
  checked-mean : E (weights S.distribution) (λ j → reciprocal (toℕ j)) ≡ + 5 / 9
  checked-mean = refl
  checked-second-reciprocal : E (weights S.distribution) (λ j → reciprocal-binomial 2 (toℕ j)) ≡ + 5 / 12
  checked-second-reciprocal = refl
  module B = BinomialMoment A 1 1 (s≤s (s≤s z≤n))
  checked-binomial : E (weights B.D.distribution) (λ j → ofℕ (choose (toℕ j) 1)) ≡ + 1 / 1
  checked-binomial = refl
  checked-binomial-formula = B.moment
