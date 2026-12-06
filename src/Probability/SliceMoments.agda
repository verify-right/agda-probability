{-# OPTIONS --safe --without-K #-}
-- Joint moments of a uniform fixed-weight vector (the slice).
--
-- For X uniform of weight w in {0,1}ⁿ and a set S of s coordinates,
--   E[Π_{i∈S} Xᵢ] = C(n − s, w − s)/C(n, w) = (w)_s/(n)_s = C(w, s)/C(n, s).
-- `inside` counts the weight-w vectors containing S (hypergeometric with
-- all of S chosen); `absorb` is C(n+1, k+1)(k+1) = (n+1)C(n, k); iterating
-- it gives the falling-factorial form, cross-multiplied (`falling`).
-- Reference: Sambale and Sinulis, arXiv:2010.16289, §2 (multislices).
module Probability.SliceMoments where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; s≤s; _≡ᵇ_; _!)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (choose)

-- Falling factorial (n)_s.
ff : ℕ → ℕ → ℕ
ff n zero = 1
ff zero (suc s) = 0
ff (suc n) (suc s) = suc n * ff n s

open import Probability.FixedWeight public using (choose-1)

absorb : ∀ n k → choose (suc n) (suc k) * suc k ≡ suc n * choose n k
absorb n k = trans (NP.*-comm (choose (suc n) (suc k)) (suc k)) (Probability.FixedWeight.absorption n k)

-- An ordered selection is an unordered selection together with an ordering.
choose-factorial : ∀ n k → choose n k * (k !) ≡ ff n k
choose-factorial n zero = refl
choose-factorial zero (suc k) = refl
choose-factorial (suc n) (suc k) = trans (regroup (choose (suc n) (suc k)) (suc k) (k !))
  (trans (cong (_* (k !)) (Probability.FixedWeight.absorption n k))
    (trans (NP.*-assoc (suc n) (choose n k) (k !)) (cong (suc n *_) (choose-factorial n k))))
  where
  regroup : ∀ a b c → a * (b * c) ≡ (b * a) * c
  regroup = solve-∀

-- C(n − s, w − s)·(n)_s = C(n, w)·(w)_s for s ≤ w.
falling : ∀ n w s → s ≤ w → choose (n ∸ s) (w ∸ s) * ff n s ≡ choose n w * ff w s
falling n w zero _ = refl
falling zero (suc w) (suc s) _ = NP.*-zeroʳ (choose (zero ∸ suc s) (w ∸ s))
falling (suc n) (suc w) (suc s) (s≤s s≤w) = begin
  choose (n ∸ s) (w ∸ s) * (suc n * ff n s)      ≡⟨ swap (choose (n ∸ s) (w ∸ s)) (suc n) (ff n s) ⟩
  suc n * (choose (n ∸ s) (w ∸ s) * ff n s)      ≡⟨ cong (suc n *_) (falling n w s s≤w) ⟩
  suc n * (choose n w * ff w s)                  ≡⟨ sym (NP.*-assoc (suc n) (choose n w) (ff w s)) ⟩
  suc n * choose n w * ff w s                    ≡⟨ cong (_* ff w s) (sym (absorb n w)) ⟩
  choose (suc n) (suc w) * suc w * ff w s        ≡⟨ NP.*-assoc (choose (suc n) (suc w)) (suc w) (ff w s) ⟩
  choose (suc n) (suc w) * (suc w * ff w s) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap = solve-∀

-- Count a k-subset of a w-subset by choosing either set first.
choose-incidence : ∀ n w k → k ≤ w →
  choose n w * choose w k ≡ choose n k * choose (n ∸ k) (w ∸ k)
choose-incidence n w k le = NP.*-cancelʳ-≡ _ _ (k !) {{NP._!≢0 k}} (trans (rearrange (choose n w) (choose w k) (k !))
  (trans (cong (choose n w *_) (choose-factorial w k))
    (trans (sym (falling n w k le))
      (trans (cong (choose (n ∸ k) (w ∸ k) *_) (sym (choose-factorial n k)))
        (trans (sym (NP.*-assoc (choose (n ∸ k) (w ∸ k)) (choose n k) (k !)))
          (cong (_* (k !)) (NP.*-comm (choose (n ∸ k) (w ∸ k)) (choose n k))))))))
  where
  rearrange : ∀ a b c → a * b * c ≡ a * (b * c)
  rearrange = NP.*-assoc

------------------------------------------------------------------------
-- Counting vectors that contain S.

open import Probability.FixedWeight using (Vector; weight; zeros; vectors; count; Event; hypergeometric)
open import Probability.WordMoments using (weight-zeros)

choose-above : ∀ n k → suc n ≤ k → choose n k ≡ 0
choose-above zero (suc k) _ = refl
choose-above (suc n) (suc k) (s≤s le) = cong₂ _+_ (choose-above n k le) (choose-above n (suc k) (NP.≤-trans le (NP.n≤1+n k)))

choose-self : ∀ n → choose n n ≡ 1
choose-self zero = refl
choose-self (suc n) = cong₂ _+_ (choose-self n) (choose-above n (suc n) NP.≤-refl)

-- #{v : |v| = w, S ⊆ v} = C(n − |S|, w − |S|).
inside : ∀ {n} (S : Vector n) w → weight S ≤ w → count (Event S w (weight S)) (vectors n) ≡ choose (n ∸ weight S) (w ∸ weight S)
inside {n} S w le = begin
  count (Event S w s) (vectors n)                         ≡⟨ cong (λ b → count (Event S b s) (vectors n)) (sym (NP.m+[n∸m]≡n le)) ⟩
  count (Event S (s + (w ∸ s)) s) (vectors n)             ≡⟨ hypergeometric S s (w ∸ s) ⟩
  choose s s * choose (zeros S) (w ∸ s)                   ≡⟨ cong₂ (λ a z → a * choose z (w ∸ s)) (choose-self s) zeros-eq ⟩
  1 * choose (n ∸ s) (w ∸ s)                              ≡⟨ NP.*-identityˡ _ ⟩
  choose (n ∸ s) (w ∸ s) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  s = weight S
  zeros-eq : zeros S ≡ n ∸ s
  zeros-eq = trans (sym (NP.m+n∸m≡n s (zeros S))) (cong (_∸ s) (weight-zeros S))

-- E[Π_{i∈S} Xᵢ]·C(n, w)·(n)_s = C(n, w)·(w)_s, i.e. E = (w)_s/(n)_s:
-- #{v : |v| = w, S ⊆ v}·(n)_s = C(n, w)·(w)_s.
moment : ∀ {n} (S : Vector n) w → weight S ≤ w →
  count (Event S w (weight S)) (vectors n) * ff n (weight S) ≡ choose n w * ff w (weight S)
moment {n} S w le = trans (cong (_* ff n (weight S)) (inside S w le)) (falling n w (weight S) le)

------------------------------------------------------------------------
-- Conditional inclusion on the slice.
--
-- For U ⊆ T with |U| = m ≤ |T| = m + s ≤ w and X uniform of weight w,
--   Pr[T ⊆ X | U ⊆ X] = (w − m)_s/(n − m)_s                (`conditional`),
-- cross-multiplied:
--   #{|v| = w, T ⊆ v}·(n − m)_s = #{|v| = w, U ⊆ v}·(w − m)_s.
-- This is the inclusion ratio used in the intersection transform: an edge
-- meeting a forced seed U in r of its k points has conditional
-- probability (w − m)_(k−r)/(n − m)_(k−r).

conditional : ∀ {n} (U T : Vector n) w s → weight T ≡ weight U + s → weight T ≤ w →
  count (Event T w (weight T)) (vectors n) * ff (n ∸ weight U) s
    ≡ count (Event U w (weight U)) (vectors n) * ff (w ∸ weight U) s
conditional {n} U T w s eq le = begin
  count (Event T w (weight T)) (vectors n) * ff (n ∸ m) s
    ≡⟨ cong (_* ff (n ∸ m) s) (inside T w le) ⟩
  choose (n ∸ weight T) (w ∸ weight T) * ff (n ∸ m) s
    ≡⟨ cong₂ (λ a b → choose a b * ff (n ∸ m) s) (shift n) (shift w) ⟩
  choose ((n ∸ m) ∸ s) ((w ∸ m) ∸ s) * ff (n ∸ m) s
    ≡⟨ falling (n ∸ m) (w ∸ m) s s≤w-m ⟩
  choose (n ∸ m) (w ∸ m) * ff (w ∸ m) s
    ≡⟨ cong (_* ff (w ∸ m) s) (sym (inside U w m≤w)) ⟩
  count (Event U w m) (vectors n) * ff (w ∸ m) s ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  m = weight U
  shift : ∀ x → x ∸ weight T ≡ (x ∸ m) ∸ s
  shift x = trans (cong (x ∸_) eq) (sym (NP.∸-+-assoc x m s))
  m≤w : m ≤ w
  m≤w = NP.≤-trans (NP.≤-trans (NP.m≤m+n m s) (NP.≤-reflexive (sym eq))) le
  s≤w-m : s ≤ w ∸ m
  s≤w-m = NP.≤-trans (NP.≤-reflexive (sym (NP.m+n∸m≡n m s))) (NP.∸-monoˡ-≤ m (NP.≤-trans (NP.≤-reflexive (sym eq)) le))

------------------------------------------------------------------------
-- Submultiplicativity of slice inclusion probabilities.
--
-- q_s = (w)_s/(n)_s satisfies q_(a+b) ≤ q_a·q_b for w ≤ n (`submultiplicative`,
-- cross-multiplied): conditioning on a present points lowers the inclusion
-- ratio of the next b. Used for disjoint components in cluster bounds.

private
  ff-suc : ∀ x b → ff x (suc b) ≡ x * ff (x ∸ 1) b
  ff-suc zero b = refl
  ff-suc (suc x) b = refl

  ff-split : ∀ x a b → ff x (a + b) ≡ ff x a * ff (x ∸ a) b
  ff-split x zero b = sym (NP.+-identityʳ (ff x b))
  ff-split zero (suc a) b = refl
  ff-split (suc x) (suc a) b = trans (cong (suc x *_) (ff-split x a b)) (sym (NP.*-assoc (suc x) (ff x a) _))

  -- (x ∸ a)·y ≤ x·(y ∸ a) for x ≤ y.
  cross : ∀ a x y → x ≤ y → (x ∸ a) * y ≤ x * (y ∸ a)
  cross zero x y _ = NP.≤-reflexive refl
  cross (suc a) zero y _ = z≤n
  cross (suc a) (suc x) (suc y) (s≤s le) = begin
    (x ∸ a) * suc y               ≡⟨ NP.*-suc (x ∸ a) y ⟩
    (x ∸ a) + (x ∸ a) * y         ≤⟨ NP.+-mono-≤ (NP.∸-monoˡ-≤ a le) (cross a x y le) ⟩
    (y ∸ a) + x * (y ∸ a)         ≡⟨⟩
    suc x * (y ∸ a) ∎
    where open NP.≤-Reasoning

  -- (x ∸ a)_b·(y)_b ≤ (x)_b·(y ∸ a)_b for x ≤ y.
  shifted : ∀ a b x y → x ≤ y → ff (x ∸ a) b * ff y b ≤ ff x b * ff (y ∸ a) b
  shifted a zero x y le = NP.≤-refl
  shifted a (suc b) x y le = begin
    ff (x ∸ a) (suc b) * ff y (suc b)
      ≡⟨ cong₂ _*_ (ff-suc (x ∸ a) b) (ff-suc y b) ⟩
    ((x ∸ a) * ff (x ∸ a ∸ 1) b) * (y * ff (y ∸ 1) b)
      ≡⟨ cong (λ z → ((x ∸ a) * ff z b) * (y * ff (y ∸ 1) b)) (trans (NP.∸-+-assoc x a 1) (trans (cong (x ∸_) (NP.+-comm a 1)) (sym (NP.∸-+-assoc x 1 a)))) ⟩
    ((x ∸ a) * ff (x ∸ 1 ∸ a) b) * (y * ff (y ∸ 1) b)
      ≡⟨ mid (x ∸ a) (ff (x ∸ 1 ∸ a) b) y (ff (y ∸ 1) b) ⟩
    ((x ∸ a) * y) * (ff (x ∸ 1 ∸ a) b * ff (y ∸ 1) b)
      ≤⟨ NP.*-mono-≤ (cross a x y le) (shifted a b (x ∸ 1) (y ∸ 1) (NP.∸-monoˡ-≤ 1 le)) ⟩
    (x * (y ∸ a)) * (ff (x ∸ 1) b * ff (y ∸ 1 ∸ a) b)
      ≡⟨ mid′ x (y ∸ a) (ff (x ∸ 1) b) (ff (y ∸ 1 ∸ a) b) ⟩
    (x * ff (x ∸ 1) b) * ((y ∸ a) * ff (y ∸ 1 ∸ a) b)
      ≡⟨ cong (λ z → (x * ff (x ∸ 1) b) * ((y ∸ a) * ff z b)) (trans (NP.∸-+-assoc y 1 a) (trans (cong (y ∸_) (NP.+-comm 1 a)) (sym (NP.∸-+-assoc y a 1)))) ⟩
    (x * ff (x ∸ 1) b) * ((y ∸ a) * ff (y ∸ a ∸ 1) b)
      ≡⟨ sym (cong₂ _*_ (ff-suc x b) (ff-suc (y ∸ a) b)) ⟩
    ff x (suc b) * ff (y ∸ a) (suc b) ∎
    where
    open NP.≤-Reasoning
    mid : ∀ p q r t → (p * q) * (r * t) ≡ (p * r) * (q * t)
    mid = solve-∀
    mid′ : ∀ p q r t → (p * q) * (r * t) ≡ (p * r) * (q * t)
    mid′ = solve-∀

-- (w)_(a+b)·(n)_a·(n)_b ≤ (w)_a·(w)_b·(n)_(a+b), i.e. q_(a+b) ≤ q_a q_b.
submultiplicative : ∀ w n a b → w ≤ n → ff w (a + b) * (ff n a * ff n b) ≤ ff w a * ff w b * ff n (a + b)
submultiplicative w n a b le = begin
  ff w (a + b) * (ff n a * ff n b)
    ≡⟨ cong (_* (ff n a * ff n b)) (ff-split w a b) ⟩
  ff w a * ff (w ∸ a) b * (ff n a * ff n b)
    ≡⟨ arrange (ff w a) (ff (w ∸ a) b) (ff n a) (ff n b) ⟩
  ff w a * ff n a * (ff (w ∸ a) b * ff n b)
    ≤⟨ NP.*-monoʳ-≤ (ff w a * ff n a) (shifted a b w n le) ⟩
  ff w a * ff n a * (ff w b * ff (n ∸ a) b)
    ≡⟨ arrange′ (ff w a) (ff n a) (ff w b) (ff (n ∸ a) b) ⟩
  ff w a * ff w b * (ff n a * ff (n ∸ a) b)
    ≡⟨ cong (ff w a * ff w b *_) (sym (ff-split n a b)) ⟩
  ff w a * ff w b * ff n (a + b) ∎
  where
  open NP.≤-Reasoning
  arrange : ∀ p q r t → p * q * (r * t) ≡ p * r * (q * t)
  arrange = solve-∀
  arrange′ : ∀ p q r t → p * q * (r * t) ≡ p * r * (q * t)
  arrange′ = solve-∀

------------------------------------------------------------------------
-- Centred singleton factors do not vanish on the slice.
--
-- With p = w/n, `moment` at s = 2 gives E[XᵢXⱼ] = w(w − 1)/(n(n − 1)), so
--   Cov(Xᵢ, Xⱼ) = −p(1 − p)/(n − 1) ≠ 0 for 0 < w < n.
-- `covariance` is the cross-multiplied identity behind this:
--   n·w(w − 1) + w(n − w) = (n − 1)·w²   (w ≤ n),
-- i.e. n²(n − 1)·(E[XᵢXⱼ] − p²) = −n·w(n − w) after dividing by n(n−1).
-- Mixed-moment expansions for independent variables (arXiv:1109.5193)
-- drop terms with a centred singleton factor; on a slice those terms are
-- O(1/n) and must be kept.
covariance : ∀ n w → w ≤ n → n * (w * (w ∸ 1)) + w * (n ∸ w) ≡ (n ∸ 1) * (w * w)
covariance n zero _ = trans (cong (_+ 0) (NP.*-zeroʳ n)) (sym (NP.*-zeroʳ (n ∸ 1)))
covariance (suc n) (suc w) (s≤s le) =
  Relation.Binary.PropositionalEquality.subst
    (λ m → suc m * (suc w * w) + suc w * (m ∸ w) ≡ m * (suc w * suc w))
    (NP.m+[n∸m]≡n le)
    (trans (cong (λ t → suc (w + (n ∸ w)) * (suc w * w) + suc w * t) (NP.m+n∸m≡n w (n ∸ w)))
      (core w (n ∸ w)))
  where
  import Relation.Binary.PropositionalEquality
  core : ∀ a d → suc (a + d) * (suc a * a) + suc a * d ≡ (a + d) * (suc a * suc a)
  core = solve-∀

------------------------------------------------------------------------
-- Falling-factorial Vandermonde:
--   Σ_{j=0}^{r} C(r, j)·(A)_(r−j)·(B)_j = (A + B)_r               (`vandermonde`).
-- It gives the intersection-transform coefficients: for N = n − m,
-- W = w − m, an edge with r of its k points outside the seed has
--   (W)_(k−r)/(N)_(k−r) = Σ_j C(r, j)·(W)_(k−j)(N − W)_j/(N)_k,
-- since (W)_(k−j) = (W)_(k−r)(W − k + r)_(r−j) and (N)_k = (N)_(k−r)(N − k + r)_r.
-- Proof by induction on A with the Pascal rule
--   (x + 1)_(s+1) = (x)_(s+1) + (s + 1)(x)_s                       (`ff-pascal`)
-- and C(r + 1, j)(r + 1 − j) = (r + 1)·C(r, j)                     (`absorb′`).

-- Σ_{j<k} f j.
below : ℕ → (ℕ → ℕ) → ℕ
below zero f = 0
below (suc k) f = below k f + f k

below-cong : ∀ k {f g : ℕ → ℕ} → (∀ j → j Data.Nat.Base.< k → f j ≡ g j) → below k f ≡ below k g
below-cong zero e = refl
below-cong (suc k) e = cong₂ _+_ (below-cong k (λ j lt → e j (NP.m<n⇒m<1+n lt))) (e k (NP.n<1+n k))
  where import Data.Nat.Base

below-+ : ∀ k (f g : ℕ → ℕ) → below k (λ j → f j + g j) ≡ below k f + below k g
below-+ zero f g = refl
below-+ (suc k) f g = trans (cong (_+ (f k + g k)) (below-+ k f g)) (swap4 (below k f) (below k g) (f k) (g k))
  where
  swap4 : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap4 = solve-∀

below-scale : ∀ k c (f : ℕ → ℕ) → below k (λ j → c * f j) ≡ c * below k f
below-scale zero c f = sym (NP.*-zeroʳ c)
below-scale (suc k) c f = trans (cong (_+ c * f k) (below-scale k c f)) (sym (NP.*-distribˡ-+ c (below k f) (f k)))

ff-tail : ∀ x s → ff x (suc s) ≡ ff x s * (x ∸ s)
ff-tail zero zero = refl
ff-tail zero (suc s) = refl
ff-tail (suc x) zero = trans (NP.*-identityʳ (suc x)) (sym (NP.+-identityʳ (suc x)))
ff-tail (suc x) (suc s) = trans (cong (suc x *_) (ff-tail x s)) (sym (NP.*-assoc (suc x) (ff x s) (x ∸ s)))

ff-above : ∀ x s → x Data.Nat.Base.< s → ff x s ≡ 0
ff-above zero (suc s) _ = refl
ff-above (suc x) (suc s) (s≤s lt) = trans (cong (suc x *_) (ff-above x s lt)) (NP.*-zeroʳ (suc x))
  where import Data.Nat.Base

ff-pascal : ∀ x s → ff (suc x) (suc s) ≡ ff x (suc s) + suc s * ff x s
ff-pascal x s with NP.≤-<-connex s x
... | inj₁ s≤x = trans (cong (_* ff x s) (sym (trans (NP.+-comm (x ∸ s) (suc s)) (cong suc (NP.m+[n∸m]≡n s≤x)))))
  (trans (NP.*-distribʳ-+ (ff x s) (x ∸ s) (suc s))
    (cong₂ _+_ (trans (NP.*-comm (x ∸ s) (ff x s)) (sym (ff-tail x s))) refl))

... | inj₂ x<s = trans (cong (suc x *_) (ff-above x s x<s))
  (trans (NP.*-zeroʳ (suc x)) (sym (cong₂ _+_ (trans (ff-tail x s) (cong (_* (x ∸ s)) (ff-above x s x<s))) (trans (cong (suc s *_) (ff-above x s x<s)) (NP.*-zeroʳ (suc s))))))

absorb′ : ∀ r j → choose (suc r) j * (suc r ∸ j) ≡ suc r * choose r j
absorb′ r zero = trans (NP.+-identityʳ (suc r) ⟨ trans ⟩ refl) (sym (NP.*-identityʳ (suc r)))
  where open import Function.Base using (_⟨_⟩_)
absorb′ r (suc j) with NP.≤-<-connex (suc j) (suc r)
... | inj₂ r<j = trans (cong (_* (r ∸ j)) (choose-above (suc r) (suc j) r<j))
    (sym (trans (cong (suc r *_) (choose-above r (suc j) (NP.≤-trans (NP.n≤1+n (suc r)) r<j))) (NP.*-zeroʳ (suc r))))
... | inj₁ (s≤s j≤r) = NP.+-cancelʳ-≡ (suc r * choose r j) (X * (r ∸ j)) (suc r * choose r (suc j)) (begin
    X * (r ∸ j) + suc r * choose r j        ≡⟨ cong (X * (r ∸ j) +_) (sym (absorb r j)) ⟩
    X * (r ∸ j) + X * suc j                 ≡⟨ sym (NP.*-distribˡ-+ X (r ∸ j) (suc j)) ⟩
    X * ((r ∸ j) + suc j)                   ≡⟨ cong (X *_) (trans (NP.+-suc (r ∸ j) j) (cong suc (NP.m∸n+n≡m j≤r))) ⟩
    X * suc r                               ≡⟨ NP.*-comm X (suc r) ⟩
    suc r * (choose r j + choose r (suc j)) ≡⟨ NP.*-distribˡ-+ (suc r) (choose r j) (choose r (suc j)) ⟩
    suc r * choose r j + suc r * choose r (suc j) ≡⟨ NP.+-comm (suc r * choose r j) _ ⟩
    suc r * choose r (suc j) + suc r * choose r j ∎)
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  X = choose (suc r) (suc j)

module _ (B : ℕ) where
  term : ℕ → ℕ → ℕ → ℕ
  term A r j = choose r j * ff A (r ∸ j) * ff B j

  V : ℕ → ℕ → ℕ
  V A r = below (suc r) (term A r)

  private
    below-zero : ∀ k (f : ℕ → ℕ) → (∀ j → j Data.Nat.Base.< k → f j ≡ 0) → below k f ≡ 0
    below-zero zero f e = refl
    below-zero (suc k) f e = cong₂ _+_ (below-zero k f (λ j lt → e j (NP.m<n⇒m<1+n lt))) (e k (NP.n<1+n k))
      where import Data.Nat.Base

    gap : ∀ r j → j Data.Nat.Base.< r → r ∸ j ≡ suc (r ∸ suc j)
    gap (suc r) zero _ = refl
    gap (suc r) (suc j) (s≤s lt) = gap r j lt
      where import Data.Nat.Base

    last : ∀ A r → term A r r ≡ ff B r
    last A r = trans (cong (λ z → choose r r * ff A z * ff B r) (NP.n∸n≡0 r))
      (trans (cong (λ c → c * 1 * ff B r) (choose-self r)) (NP.+-identityʳ (ff B r)))

    -- One more element in A: term_{A+1} = term_A + (r+1)·term_A at r.
    step-term : ∀ A r j → j Data.Nat.Base.< suc r →
      term (suc A) (suc r) j ≡ term A (suc r) j + suc r * term A r j
    step-term A r j lt = begin
      choose (suc r) j * ff (suc A) (suc r ∸ j) * ff B j
        ≡⟨ cong (λ z → choose (suc r) j * ff (suc A) z * ff B j) (gap (suc r) j lt) ⟩
      choose (suc r) j * ff (suc A) (suc k) * ff B j
        ≡⟨ cong (λ z → choose (suc r) j * z * ff B j) (ff-pascal A k) ⟩
      choose (suc r) j * (ff A (suc k) + suc k * ff A k) * ff B j
        ≡⟨ expand (choose (suc r) j) (ff A (suc k)) (suc k) (ff A k) (ff B j) ⟩
      choose (suc r) j * ff A (suc k) * ff B j + choose (suc r) j * suc k * ff A k * ff B j
        ≡⟨ cong₂ _+_ (cong (λ z → choose (suc r) j * ff A z * ff B j) (sym (gap (suc r) j lt)))
             (cong (λ z → z * ff A k * ff B j) (trans (cong (choose (suc r) j *_) (sym (gap (suc r) j lt))) (absorb′ r j))) ⟩
      term A (suc r) j + suc r * choose r j * ff A k * ff B j
        ≡⟨ cong (term A (suc r) j +_) (trans (assoc3 (suc r) (choose r j) (ff A k) (ff B j))
             (cong (λ z → suc r * (choose r j * ff A z * ff B j)) (sym (k≡ r j lt)))) ⟩
      term A (suc r) j + suc r * term A r j ∎
      where
      open Relation.Binary.PropositionalEquality.≡-Reasoning
      import Relation.Binary.PropositionalEquality
      k = suc r ∸ suc j
      k≡ : ∀ r j → j Data.Nat.Base.< suc r → r ∸ j ≡ suc r ∸ suc j
      k≡ r j _ = refl
      expand : ∀ c x y z b → c * (x + y * z) * b ≡ c * x * b + c * y * z * b
      expand = solve-∀
      assoc3 : ∀ a b c d → a * b * c * d ≡ a * (b * c * d)
      assoc3 = solve-∀

  vandermonde : ∀ A r → V A r ≡ ff (A + B) r
  vandermonde A zero = trans (NP.+-identityˡ _) (trans (NP.+-identityʳ _) (NP.*-identityʳ 1 ⟨ trans ⟩ refl))
    where open import Function.Base using (_⟨_⟩_)
  vandermonde zero (suc r) =
    trans (cong (_+ term 0 (suc r) (suc r)) (below-zero (suc r) (term 0 (suc r)) zero-term))
      (last 0 (suc r))
    where
    zero-term : ∀ j → j Data.Nat.Base.< suc r → term 0 (suc r) j ≡ 0
    zero-term j lt = trans (cong (λ z → choose (suc r) j * ff 0 z * ff B j) (gap (suc r) j lt))
      (trans (cong (_* ff B j) (NP.*-zeroʳ (choose (suc r) j))) refl)
      where import Data.Nat.Base
  vandermonde (suc A) (suc r) = begin
    below (suc r) (term (suc A) (suc r)) + term (suc A) (suc r) (suc r)
      ≡⟨ cong₂ _+_ (below-cong (suc r) (step-term A r)) (trans (last (suc A) (suc r)) (sym (last A (suc r)))) ⟩
    below (suc r) (λ j → term A (suc r) j + suc r * term A r j) + term A (suc r) (suc r)
      ≡⟨ cong (_+ term A (suc r) (suc r)) (trans (below-+ (suc r) _ _) (cong (below (suc r) (term A (suc r)) +_) (below-scale (suc r) (suc r) (term A r)))) ⟩
    below (suc r) (term A (suc r)) + suc r * V A r + term A (suc r) (suc r)
      ≡⟨ swap (below (suc r) (term A (suc r))) (suc r * V A r) (term A (suc r) (suc r)) ⟩
    V A (suc r) + suc r * V A r
      ≡⟨ cong₂ _+_ (vandermonde A (suc r)) (cong (suc r *_) (vandermonde A r)) ⟩
    ff (A + B) (suc r) + suc r * ff (A + B) r
      ≡⟨ sym (ff-pascal (A + B) r) ⟩
    ff (suc A + B) (suc r) ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    import Relation.Binary.PropositionalEquality
    swap : ∀ a b c → a + b + c ≡ a + c + b
    swap = solve-∀
