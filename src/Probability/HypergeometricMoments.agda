{-# OPTIONS --safe --without-K #-}
-- Binomial moments of fixed-weight overlap counts.
-- See Filmus, O'Donnell and Wu, "A log-Sobolev inequality for the multislice, with applications",
-- https://arxiv.org/abs/1809.03546, §2.3 for the hypergeometric law.
module Probability.HypergeometricMoments where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Bool.Base using (if_then_else_)
import Data.Sum.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Probability.FixedWeight using (Vector; weight; zeros; common; vectors; choose; total; upto; upto-shift-zero; upto-suc-shift; weighted-overlap)
open import Probability.SliceMoments using (choose-above; choose-incidence)
open import Probability.Shells using (vandermonde)
open import Probability.WordMoments using (weight-zeros)

private
  upto-cong : ∀ {f g : ℕ → ℕ} r → (∀ j → j ≤ r → f j ≡ g j) → upto f r ≡ upto g r
  upto-cong zero h = h zero z≤n
  upto-cong (suc r) h = cong₂ _+_ (upto-cong r (λ j le → h j (N.m≤n⇒m≤1+n le))) (h (suc r) N.≤-refl)

  upto-scale : ∀ c f r → upto (λ j → c * f j) r ≡ c * upto f r
  upto-scale c f zero = refl
  upto-scale c f (suc r) = trans (cong (_+ c * f (suc r)) (upto-scale c f r))
    (sym (N.*-distribˡ-+ c (upto f r) (f (suc r))))

  cancel-prefix : ∀ k x y → (k + x) ∸ (k + y) ≡ x ∸ y
  cancel-prefix zero x y = refl
  cancel-prefix (suc k) x y = cancel-prefix k x y

-- The histogram sum counts a k-subset of the observed overlap.
binomial-histogram : ∀ a b k r →
  upto (λ j → choose j k * (choose a j * choose b ((k + r) ∸ j))) (k + r) ≡
  choose a k * choose ((a ∸ k) + b) r
binomial-histogram a b k r = trans (upto-shift-zero f k r zeroes)
  (trans (upto-cong r (λ j _ → term j))
    (trans (upto-scale (choose a k) (λ j → choose (a ∸ k) j * choose b (r ∸ j)) r)
      (cong (choose a k *_) (vandermonde (a ∸ k) b r))))
  where
  f : ℕ → ℕ
  f j = choose j k * (choose a j * choose b ((k + r) ∸ j))
  zeroes : ∀ j → j < k → f j ≡ 0
  zeroes j lt = cong (_* (choose a j * choose b ((k + r) ∸ j))) (choose-above j k lt)
  term : ∀ j → f (k + j) ≡ choose a k * (choose (a ∸ k) j * choose b (r ∸ j))
  term j = trans (arrange (choose (k + j) k) (choose a (k + j)) (choose b ((k + r) ∸ (k + j))))
    (trans (cong (_* choose b ((k + r) ∸ (k + j))) (choose-incidence a (k + j) k (N.m≤m+n k j)))
      (trans (cong₂ (λ x y → (choose a k * choose (a ∸ k) x) * choose b y)
        (N.m+n∸m≡n k j) (cancel-prefix k r j))
        (N.*-assoc (choose a k) (choose (a ∸ k) j) (choose b (r ∸ j)))))
    where
    arrange : ∀ x y z → x * (y * z) ≡ (y * x) * z
    arrange = solve-∀

-- Sum the first k terms of f, excluding index k.
prefix : (ℕ → ℕ) → ℕ → ℕ
prefix f zero = zero
prefix f (suc k) = f zero + prefix (λ j → f (suc j)) k

-- Split a finite sum into its prefix and the shifted remainder.
upto-prefix : ∀ (f : ℕ → ℕ) k r →
  prefix f k + upto (λ j → f (k + j)) r ≡ upto f (k + r)
upto-prefix f zero r = refl
upto-prefix f (suc k) r = trans (N.+-assoc (f zero) (prefix (λ j → f (suc j)) k) (upto (λ j → f (suc (k + j))) r))
  (trans (cong (f zero +_) (upto-prefix (λ j → f (suc j)) k r)) (sym (upto-suc-shift f (k + r))))

-- Shifted Vandermonde numerator for an arbitrary number of marked positions.
-- The prefix contains exactly the terms omitted by the shift.
inverse-numerator-general : ∀ a b t r →
  let f = λ j → choose (t + a) j * choose b ((t + r) ∸ j)
  in prefix f t + upto (λ j → choose (t + a) (t + j) * choose b (r ∸ j)) r ≡
     choose ((t + a) + b) (t + r)
inverse-numerator-general a b t r = trans (cong (prefix f t +_) (sym shifted))
  (trans (upto-prefix f t r) (vandermonde (t + a) b (t + r)))
  where
  f = λ j → choose (t + a) j * choose b ((t + r) ∸ j)
  shifted : upto (λ j → f (t + j)) r ≡ upto (λ j → choose (t + a) (t + j) * choose b (r ∸ j)) r
  shifted = upto-cong r (λ j _ → cong (λ z → choose (t + a) (t + j) * choose b z) (cancel-prefix t r j))

-- Count nested subsets in two ways. This clears a rising-factorial
-- denominator without division.
shifted-absorption : ∀ a t j →
  choose (t + a) (t + j) * choose (t + j) t ≡ choose (t + a) t * choose a j
shifted-absorption a t j = trans (choose-incidence (t + a) (t + j) t (N.m≤m+n t j))
  (cong₂ (λ x y → choose (t + a) t * choose x y)
    (N.m+n∸m≡n t a) (N.m+n∸m≡n t j))

private
  shifted-example : choose 4 3 * choose 3 2 ≡ 12
  shifted-example = refl

-- The one-position numerator is the first nontrivial shifted case.
inverse-numerator : ∀ a b r →
  choose b (suc r) + upto (λ j → choose (suc a) (suc j) * choose b (r ∸ j)) r ≡
  choose (suc a + b) (suc r)
inverse-numerator a b r = trans (cong (_+ upto (λ j → choose (suc a) (suc j) * choose b (r ∸ j)) r)
  (sym (trans (N.+-identityʳ (1 * choose b (suc r))) (N.*-identityˡ (choose b (suc r))))))
  (inverse-numerator-general a b 1 r)

-- Unnormalized E[C(X,k)] for X = |A ∩ V|, |V| = k+r.
-- Divide by C(n,k+r) only when that shell has positive size.
overlap-binomial-moment : ∀ {n} (A : Vector n) k r →
  total (λ v → if weight v ≡ᵇ (k + r) then choose (common A v) k else 0) (vectors n) ≡
  choose (weight A) k * choose ((weight A ∸ k) + zeros A) r
overlap-binomial-moment A k r = trans (weighted-overlap A (k + r) (λ j → choose j k))
  (binomial-histogram (weight A) (zeros A) k r)

-- If k ≤ |A|, the remaining population has size n-k.
overlap-binomial-moment-n : ∀ {n} (A : Vector n) k r → k ≤ weight A →
  total (λ v → if weight v ≡ᵇ (k + r) then choose (common A v) k else 0) (vectors n) ≡
  choose (weight A) k * choose (n ∸ k) r
overlap-binomial-moment-n {n} A k r le = trans (overlap-binomial-moment A k r)
  (cong (λ z → choose (weight A) k * choose z r)
    (trans (sym (N.+-∸-comm (zeros A) le)) (cong (_∸ k) (weight-zeros A))))

-- If k exceeds |A|, both sides vanish; no size hypothesis is needed.
overlap-binomial-moment-general : ∀ {n} (A : Vector n) k r →
  total (λ v → if weight v ≡ᵇ (k + r) then choose (common A v) k else 0) (vectors n) ≡
  choose (weight A) k * choose (n ∸ k) r
overlap-binomial-moment-general {n} A k r with N.≤-<-connex k (weight A)
... | Data.Sum.Base.inj₁ le = overlap-binomial-moment-n A k r le
... | Data.Sum.Base.inj₂ lt = trans (overlap-binomial-moment A k r)
  (trans (cong (_* choose ((weight A ∸ k) + zeros A) r) (choose-above (weight A) k lt))
    (sym (cong (_* choose (n ∸ k) r) (choose-above (weight A) k lt))))

-- Among the six 2-subsets of four coordinates, the overlap with a fixed
-- 2-subset has total 0 + 4·1 + 1·2 = 6.
private
  open import Data.Fin.Base using (toℕ)
  open import Data.Nat.Base using (_<ᵇ_)
  A : Vector 4
  A i = toℕ i <ᵇ 2

  example : total (λ v → if weight v ≡ᵇ 2 then common A v else 0) (vectors 4) ≡ 6
  example = refl

  example-formula : choose (weight A) 1 * choose ((weight A ∸ 1) + zeros A) 1 ≡ 6
  example-formula = refl
