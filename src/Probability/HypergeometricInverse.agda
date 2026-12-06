{-# OPTIONS --safe --without-K #-}
-- Reciprocal moments of the hypergeometric overlap count.
-- Constructive counterpart of Filmus, O'Donnell and Wu, Lemma 3:
-- https://arxiv.org/abs/1809.03546
module Probability.HypergeometricInverse where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; 1/_; _/_)
open import Data.Integer.Base using (+_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_ )
open import Probability.ParityMonotone using (positive)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.Rational using (ofℕ; ofℕ-suc-positive; ofℕ-nonneg)
open import Probability.FixedWeight using (choose; absorption; upto)
open import Probability.HypergeometricMoments using (inverse-numerator)

ofℕ-add : ∀ a b → ofℕ (a + b) ≡ ofℕ a Q.+ ofℕ b
ofℕ-add zero b = sym (QP.+-identityˡ (ofℕ b))
ofℕ-add (suc a) b = trans (cong (1ℚ Q.+_) (ofℕ-add a b)) (sym (QP.+-assoc 1ℚ (ofℕ a) (ofℕ b)))

ofℕ-mul : ∀ a b → ofℕ (a * b) ≡ ofℕ a Q.* ofℕ b
ofℕ-mul zero b = sym (QP.*-zeroˡ (ofℕ b))
ofℕ-mul (suc a) b = trans (ofℕ-add b (a * b))
  (trans (cong (ofℕ b Q.+_) (ofℕ-mul a b))
    (trans (cong₂ Q._+_ (sym (QP.*-identityˡ (ofℕ b))) refl) (sym (QP.*-distribʳ-+ (ofℕ b) 1ℚ (ofℕ a)))))

-- All denominators are positive by construction.
reciprocal : ℕ → ℚ
reciprocal j = 1/_ (ofℕ (suc j)) {{QP.pos⇒nonZero (ofℕ (suc j)) {{ofℕ-suc-positive j}}}}

private
  arrange₁ : ∀ u v c b → v Q.* (c Q.* u Q.* b) ≡ u Q.* ((v Q.* c) Q.* b)
  arrange₁ = solve-∀
  arrange₂ : ∀ u v c b → u Q.* ((v Q.* c) Q.* b) ≡ (u Q.* v) Q.* (c Q.* b)
  arrange₂ = solve-∀

-- The binomial absorption identity removes the reciprocal term-by-term.
absorb-reciprocal : ∀ a j b →
  ofℕ (suc a) Q.* (ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ b) ≡
  ofℕ (choose (suc a) (suc j)) Q.* ofℕ b
absorb-reciprocal a j b = trans (arrange₁ u v c z)
  (trans (cong (λ t → u Q.* (t Q.* z)) (sym absorbed))
  (trans (arrange₂ u d c′ z)
  (trans (cong (Q._* (c′ Q.* z)) (QP.*-inverseˡ d {{QP.pos⇒nonZero d {{ofℕ-suc-positive j}}}})) (QP.*-identityˡ (c′ Q.* z)))))
  where
  u = reciprocal j
  d = ofℕ (suc j)
  v = ofℕ (suc a)
  c = ofℕ (choose a j)
  c′ = ofℕ (choose (suc a) (suc j))
  z = ofℕ b
  absorbed : d Q.* c′ ≡ v Q.* c
  absorbed = trans (sym (ofℕ-mul (suc j) (choose (suc a) (suc j))))
    (trans (cong ofℕ (absorption a j)) (ofℕ-mul (suc a) (choose a j)))

-- A finite sum indexed from 0 to r, with the same order as `upto`.
upTo : (ℕ → ℚ) → ℕ → ℚ
upTo f zero = f zero
upTo f (suc r) = upTo f r Q.+ f (suc r)

-- Clearing the factor a+1 turns the reciprocal sum into the shifted
-- Vandermonde numerator. This form needs no subtraction or shell division.
inverse-histogram : ∀ a b r →
  ofℕ (choose b (suc r)) Q.+
  ofℕ (suc a) Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r ≡
  ofℕ (choose (suc a + b) (suc r))
inverse-histogram a b r = trans (cong (ofℕ (choose b (suc r)) Q.+_) (scaled r))
  (trans (sym (ofℕ-add (choose b (suc r)) (upto g r))) (cong ofℕ (inverse-numerator a b r)))
  where
  g : ℕ → ℕ
  g j = choose (suc a) (suc j) * choose b (r ∸ j)
  f : ℕ → ℚ
  f j = ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))
  scaled : ∀ t → ofℕ (suc a) Q.* upTo f t ≡ ofℕ (upto g t)
  scaled zero = trans (absorb-reciprocal a zero (choose b (r ∸ zero))) (sym (ofℕ-mul (choose (suc a) 1) (choose b (r ∸ zero))))
  scaled (suc t) = trans (QP.*-distribˡ-+ (ofℕ (suc a)) (upTo f t) (f (suc t)))
    (trans (cong₂ Q._+_ (scaled t) (trans (absorb-reciprocal a (suc t) (choose b (r ∸ suc t)))
      (sym (ofℕ-mul (choose (suc a) (suc (suc t))) (choose b (r ∸ suc t))))))
      (sym (ofℕ-add (upto g t) (g (suc t)))))

-- Divide by the nonempty sampling shell to obtain its reciprocal moment.
-- The explicit nonzero instance is the only condition on normalization.
normalized-inverse-moment : ∀ a b r →
  {{_ : Q.NonZero (ofℕ (choose (a + b) r))}} →
  let shell⁻¹ = 1/_ (ofℕ (choose (a + b) r))
      moment = shell⁻¹ Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r
  in shell⁻¹ Q.* ofℕ (choose b (suc r)) Q.+ ofℕ (suc a) Q.* moment ≡
     shell⁻¹ Q.* ofℕ (choose (suc a + b) (suc r))
normalized-inverse-moment a b r {{nz}} = trans (sym (rearrange h c v s))
  (cong (h Q.*_) (inverse-histogram a b r))
  where
  h = 1/_ (ofℕ (choose (a + b) r)) {{nz}}
  c = ofℕ (choose b (suc r))
  v = ofℕ (suc a)
  s = upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r
  rearrange : ∀ h c v s → h Q.* (c Q.+ v Q.* s) ≡ h Q.* c Q.+ v Q.* (h Q.* s)
  rearrange = solve-∀

-- Two marked positions in a four-position population, sampled twice.
example : ofℕ (choose 2 3) Q.+ ofℕ 3 Q.*
  upTo (λ j → ofℕ (choose 2 j) Q.* reciprocal j Q.* ofℕ (choose 2 (2 ∸ j))) 2 ≡ ofℕ 10
example = inverse-histogram 2 2 2

example-sum : upTo (λ j → ofℕ (choose 2 j) Q.* reciprocal j Q.* ofℕ (choose 2 (2 ∸ j))) 2 ≡ + 10 / 3
example-sum = refl

-- Discarding the nonnegative excluded-shell term yields an upper bound.
inverse-histogram-bound : ∀ a b r →
  ofℕ (suc a) Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r Q.≤
  ofℕ (choose (suc a + b) (suc r))
inverse-histogram-bound a b r = subst (x Q.≤_) (inverse-histogram a b r)
  (subst (Q._≤ ofℕ (choose b (suc r)) Q.+ x) (QP.+-identityˡ x)
    (QP.+-monoˡ-≤ x (ofℕ-nonneg (choose b (suc r)))))
  where
  x = ofℕ (suc a) Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r

normalized-inverse-bound : ∀ a b r →
  {{positive : Q.Positive (ofℕ (choose (a + b) r))}} →
  let shell⁻¹ = 1/_ (ofℕ (choose (a + b) r)) {{QP.pos⇒nonZero (ofℕ (choose (a + b) r)) {{positive}}}}
  in ofℕ (suc a) Q.* (shell⁻¹ Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r) Q.≤
     shell⁻¹ Q.* ofℕ (choose (suc a + b) (suc r))
normalized-inverse-bound a b r {{positive}} = subst (Q._≤ h Q.* d) (reorder h v s)
  (QP.*-monoˡ-≤-nonNeg h {{h-nonnegative}} (inverse-histogram-bound a b r))
  where
  shell = ofℕ (choose (a + b) r)
  h = 1/_ shell {{QP.pos⇒nonZero shell {{positive}}}}
  h-nonnegative : Q.NonNegative h
  h-nonnegative = QP.pos⇒nonNeg h {{QP.1/pos⇒pos shell {{positive}}}}
  v = ofℕ (suc a)
  d = ofℕ (choose (suc a + b) (suc r))
  s = upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r
  reorder : ∀ x y z → x Q.* (y Q.* z) ≡ y Q.* (x Q.* z)
  reorder = solve-∀

-- Ratio of consecutive shell sizes, written without division by zero.
shell-ratio : ∀ n r → {{nz : Q.NonZero (ofℕ (choose n r))}} →
  1/_ (ofℕ (choose n r)) {{nz}} Q.* ofℕ (choose (suc n) (suc r)) ≡
  ofℕ (suc n) Q.* reciprocal r
shell-ratio n r {{nz}} = trans (sym (QP.*-identityˡ (h Q.* d′)))
  (trans (cong (Q._* (h Q.* d′)) (sym (QP.*-inverseˡ u {{u-nz}})))
  (trans (reorder₁ v h u d′)
  (trans (cong (λ z → v Q.* (h Q.* z)) absorptionℚ)
  (trans (reorder₂ v h m d)
  (trans (cong (Q._* (m Q.* v)) (QP.*-inverseˡ d {{nz}})) (QP.*-identityˡ (m Q.* v)))))))
  where
  d = ofℕ (choose n r)
  d′ = ofℕ (choose (suc n) (suc r))
  u = ofℕ (suc r)
  m = ofℕ (suc n)
  h = 1/_ d {{nz}}
  v = reciprocal r
  u-nz = QP.pos⇒nonZero u {{ofℕ-suc-positive r}}
  absorptionℚ : u Q.* d′ ≡ m Q.* d
  absorptionℚ = trans (sym (ofℕ-mul (suc r) (choose (suc n) (suc r))))
    (trans (cong ofℕ (absorption n r)) (ofℕ-mul (suc n) (choose n r)))
  reorder₁ : ∀ v h u d′ → (v Q.* u) Q.* (h Q.* d′) ≡ v Q.* (h Q.* (u Q.* d′))
  reorder₁ = solve-∀
  reorder₂ : ∀ v h m d → v Q.* (h Q.* (m Q.* d)) ≡ (h Q.* d) Q.* (m Q.* v)
  reorder₂ = solve-∀

-- The numerical upper bound in Filmus, O'Donnell and Wu, Lemma 3,
-- expressed for the explicit hypergeometric histogram.
inverse-moment-upper : ∀ a b r →
  {{positive : Q.Positive (ofℕ (choose (a + b) r))}} →
  let shell⁻¹ = 1/_ (ofℕ (choose (a + b) r)) {{QP.pos⇒nonZero (ofℕ (choose (a + b) r)) {{positive}}}}
  in shell⁻¹ Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r Q.≤
     ofℕ (suc (a + b)) Q.* reciprocal r Q.* reciprocal a
inverse-moment-upper a b r {{positive}} = subst (Q._≤ rhs) left
  (subst (v Q.* (vA Q.* moment) Q.≤_) right
    (QP.*-monoˡ-≤-nonNeg v {{v-nonnegative}} (normalized-inverse-bound a b r {{positive}})))
  where
  shell = ofℕ (choose (a + b) r)
  nz = QP.pos⇒nonZero shell {{positive}}
  h = 1/_ shell {{nz}}
  v = reciprocal a
  vA = ofℕ (suc a)
  d = ofℕ (choose (suc a + b) (suc r))
  moment = h Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r
  rhs = ofℕ (suc (a + b)) Q.* reciprocal r Q.* reciprocal a
  v-nonnegative : Q.NonNegative v
  v-nonnegative = QP.pos⇒nonNeg v {{QP.1/pos⇒pos vA {{ofℕ-suc-positive a}}}}
  left : v Q.* (vA Q.* moment) ≡ moment
  left = trans (sym (QP.*-assoc v vA moment))
    (trans (cong (Q._* moment) (QP.*-inverseˡ vA {{QP.pos⇒nonZero vA {{ofℕ-suc-positive a}}}})) (QP.*-identityˡ moment))
  right : v Q.* (h Q.* d) ≡ rhs
  right = trans (cong (v Q.*_) (shell-ratio (a + b) r {{nz}})) (reorder v (ofℕ (suc (a + b))) (reciprocal r))
    where
    reorder : ∀ x y z → x Q.* (y Q.* z) ≡ (y Q.* z) Q.* x
    reorder = solve-∀

-- Sampling at most the population size gives a positive shell count.
choose-positive : ∀ n r → r ≤ n → 0 < choose n r
choose-positive n r le with NP.m≤n⇒∃[o]m+o≡n le
... | o , eq = subst (λ m → 0 < choose m r) eq (positive r o)

shell-positive : ∀ n r → r ≤ n → Q.Positive (ofℕ (choose n r))
shell-positive n r le with choose n r | choose-positive n r le
... | zero | ()
... | suc k | _ = ofℕ-suc-positive k

inverse-moment-upper-valid : ∀ a b r (valid : r ≤ a + b) →
  let shell⁻¹ = 1/_ (ofℕ (choose (a + b) r)) {{QP.pos⇒nonZero (ofℕ (choose (a + b) r)) {{shell-positive (a + b) r valid}}}}
  in shell⁻¹ Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal j Q.* ofℕ (choose b (r ∸ j))) r Q.≤
     ofℕ (suc (a + b)) Q.* reciprocal r Q.* reciprocal a
inverse-moment-upper-valid a b r valid = inverse-moment-upper a b r {{shell-positive (a + b) r valid}}

-- The reciprocal of the positive binomial coefficient C(t+j,t).
reciprocal-binomial : ℕ → ℕ → ℚ
reciprocal-binomial t j = 1/_ (ofℕ (choose (t + j) t))
  {{QP.pos⇒nonZero (ofℕ (choose (t + j) t)) {{shell-positive (t + j) t (NP.m≤m+n t j)}}}}

-- General denominator clearing, obtained from nested-subset counting.
absorb-reciprocal-binomial : ∀ a t j →
  ofℕ (choose (t + a) t) Q.* (ofℕ (choose a j) Q.* reciprocal-binomial t j) ≡
  ofℕ (choose (t + a) (t + j))
absorb-reciprocal-binomial a t j = trans (rearrange k c u)
  (trans (cong (u Q.*_) (sym incidence))
    (trans (reassociate u d v)
      (trans (cong (Q._* v) (QP.*-inverseˡ d {{nz}})) (QP.*-identityˡ v))))
  where
  import Probability.HypergeometricMoments as HM
  k = ofℕ (choose (t + a) t)
  c = ofℕ (choose a j)
  d = ofℕ (choose (t + j) t)
  v = ofℕ (choose (t + a) (t + j))
  u = reciprocal-binomial t j
  nz = QP.pos⇒nonZero d {{shell-positive (t + j) t (NP.m≤m+n t j)}}
  incidence : d Q.* v ≡ k Q.* c
  incidence = trans (QP.*-comm d v)
    (trans (sym (ofℕ-mul (choose (t + a) (t + j)) (choose (t + j) t)))
      (trans (cong ofℕ (HM.shifted-absorption a t j)) (ofℕ-mul (choose (t + a) t) (choose a j))))
  rearrange : ∀ x y z → x Q.* (y Q.* z) ≡ z Q.* (x Q.* y)
  rearrange = solve-∀
  reassociate : ∀ x y z → x Q.* (y Q.* z) ≡ (x Q.* y) Q.* z
  reassociate = solve-∀

-- Exact higher reciprocal-binomial histogram identity before shell division.
inverse-binomial-histogram : ∀ a b t r →
  let p = λ j → choose (t + a) j * choose b ((t + r) ∸ j)
  in ofℕ (Probability.HypergeometricMoments.prefix p t) Q.+
     ofℕ (choose (t + a) t) Q.* upTo (λ j → ofℕ (choose a j) Q.* reciprocal-binomial t j Q.* ofℕ (choose b (r ∸ j))) r ≡
     ofℕ (choose ((t + a) + b) (t + r))
inverse-binomial-histogram a b t r = trans (cong (ofℕ (HM.prefix p t) Q.+_) (scaled r))
  (trans (sym (ofℕ-add (HM.prefix p t) (upto g r))) (cong ofℕ (HM.inverse-numerator-general a b t r)))
  where
  import Probability.HypergeometricMoments as HM
  p = λ j → choose (t + a) j * choose b ((t + r) ∸ j)
  g = λ j → choose (t + a) (t + j) * choose b (r ∸ j)
  f = λ j → ofℕ (choose a j) Q.* reciprocal-binomial t j Q.* ofℕ (choose b (r ∸ j))
  k = ofℕ (choose (t + a) t)
  step : ∀ j → k Q.* f j ≡ ofℕ (g j)
  step j = trans (arrange k (ofℕ (choose a j)) (reciprocal-binomial t j) (ofℕ (choose b (r ∸ j))))
    (trans (cong (Q._* ofℕ (choose b (r ∸ j))) (absorb-reciprocal-binomial a t j)) (sym (ofℕ-mul (choose (t + a) (t + j)) (choose b (r ∸ j)))))
    where
    arrange : ∀ k c d z → k Q.* (c Q.* d Q.* z) ≡ (k Q.* (c Q.* d)) Q.* z
    arrange = solve-∀
  scaled : ∀ q → k Q.* upTo f q ≡ ofℕ (upto g q)
  scaled zero = step zero
  scaled (suc q) = trans (QP.*-distribˡ-+ k (upTo f q) (f (suc q)))
    (trans (cong₂ Q._+_ (scaled q) (step (suc q))) (sym (ofℕ-add (upto g q) (g (suc q)))))
