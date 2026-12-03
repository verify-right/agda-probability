{-# OPTIONS --safe --without-K #-}
-- Lemire's multiply-shift reduction (D. Lemire, "Fast random integer
-- generation in an interval", ACM TOMACS 29(1), 2019,
-- https://doi.org/10.1145/3230636), without its rejection step: a uniform
-- r < N is mapped to ⌊r·m/N⌋ < m. HQC's SampleFixedWeightVect uses it with
-- N = 2³².
--
-- `preimages c` = #{r < N : ⌊r·m/N⌋ = c}. With q = ⌊N/m⌋:
--
--   q ≤ preimages c ≤ q + 1        (`lower`, `upper`)
--
-- The fiber of c is {r : c·N ≤ r·m < (c+1)·N}. `below x` counts r < N with
-- r·m < x and satisfies x ≤ below x · m < x + m (`below-bounds`); the fiber
-- size is below((c+1)N) − below(cN), which the two inequalities pin down.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _/_; _%_; _≤_; _<_; _<ᵇ_; _≡ᵇ_; NonZero; z≤n; s≤s)
module Probability.Lemire (N m : ℕ) .{{_ : NonZero N}} .{{_ : NonZero m}} where

import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n<n; m/n*n≤m; m<n*o⇒m/o<n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; toℕ; fromℕ; inject₁)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.Counting using (sum; indicator)

------------------------------------------------------------------------
-- Counting r < R by a predicate on ℕ.

count : (ℕ → Bool) → ℕ → ℕ
count P R = sum {R} (λ r → indicator (P (toℕ r)))

private
  sum-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
  sum-cong {zero} e = refl
  sum-cong {suc n} e = cong₂ _+_ (e Fin.zero) (sum-cong (λ i → e (Fin.suc i)))
    where import Data.Fin.Base as Fin

count-suc : ∀ P R → count P (suc R) ≡ count P R + indicator (P R)
count-suc P zero = NP.+-identityʳ (indicator (P 0))
count-suc P (suc R) = trans (cong (indicator (P 0) +_) (count-suc (λ r → P (suc r)) R))
  (sym (NP.+-assoc (indicator (P 0)) (count (λ r → P (suc r)) R) (indicator (P (suc R)))))

count-all : ∀ P R → (∀ r → r < R → P r ≡ true) → count P R ≡ R
count-all P zero h = refl
count-all P (suc R) h = trans (count-suc P R) (trans (cong₂ _+_ (count-all P R (λ r r<R → h r (NP.m<n⇒m<1+n r<R)))
  (cong indicator (h R NP.≤-refl))) (NP.+-comm R 1))

count-+ : ∀ P Q S R → (∀ r → indicator (P r) + indicator (Q r) ≡ indicator (S r)) → count P R + count Q R ≡ count S R
count-+ P Q S zero h = refl
count-+ P Q S (suc R) h = trans (cong₂ _+_ (count-suc P R) (count-suc Q R))
  (trans (regroup (count P R) (indicator (P R)) (count Q R) (indicator (Q R)))
    (trans (cong₂ _+_ (count-+ P Q S R h) (h R)) (sym (count-suc S R))))
  where
  regroup : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  regroup = solve-∀

------------------------------------------------------------------------
-- below x = #{r < N : r·m < x}.

private
  T-true : ∀ {b} → T b → b ≡ true
  T-true {true} _ = refl

  T-false : ∀ {b} → b ≡ false → T b → ∀ {A : Set} → A
  T-false refl ()

  0<m : 0 < m
  0<m = >-nonZero⁻¹ m
    where open import Data.Nat.Base using (>-nonZero⁻¹)

below : ℕ → ℕ → ℕ
below x R = count (λ r → r * m <ᵇ x) R

-- For x ≤ R·m: x ≤ below·m < x + m, i.e. below = ⌈x/m⌉.
below-bounds : ∀ R x → x ≤ R * m → x ≤ below x R * m × below x R * m < x + m
below-bounds zero x x≤0 rewrite NP.n≤0⇒n≡0 x≤0 = z≤n , 0<m
below-bounds (suc R) x x≤ with R * m <ᵇ x in lt
... | true = subst (λ b → x ≤ b * m × b * m < x + m) (sym total) (x≤ , top)
  where
  Rm<x : R * m < x
  Rm<x = NP.<ᵇ⇒< (R * m) x (subst T (sym lt) tt)
  all : count (λ r → r * m <ᵇ x) R ≡ R
  all = count-all (λ r → r * m <ᵇ x) R (λ r r<R → T-true (NP.<⇒<ᵇ (NP.≤-<-trans (NP.*-monoˡ-≤ m (NP.<⇒≤ r<R)) Rm<x)))
  total : below x (suc R) ≡ suc R
  total = trans (count-suc (λ r → r * m <ᵇ x) R) (trans (cong₂ _+_ all (cong indicator lt)) (NP.+-comm R 1))
  top : suc R * m < x + m
  top = subst (_< x + m) (NP.+-comm (R * m) m) (NP.+-monoˡ-< m Rm<x)
... | false = subst (λ b → x ≤ b * m × b * m < x + m) (sym same) (below-bounds R x (NP.≮⇒≥ λ Rm<x → T-false lt (NP.<⇒<ᵇ Rm<x)))
  where
  same : below x (suc R) ≡ below x R
  same = trans (count-suc (λ r → r * m <ᵇ x) R) (trans (cong (below x R +_) (cong indicator lt)) (NP.+-identityʳ _))

------------------------------------------------------------------------
-- Fibers.

preimages : ℕ → ℕ
preimages c = count (λ r → (r * m) / N ≡ᵇ c) N

private
  -- x < c·N iff ⌊x/N⌋ < c.
  lt-div : ∀ x c → (x <ᵇ c * N) ≡ (x / N <ᵇ c)
  lt-div x c = bool-ext (λ h → NP.<⇒<ᵇ (m<n*o⇒m/o<n {n = c} {o = N} (NP.<ᵇ⇒< x (c * N) h)))
                        (λ h → NP.<⇒<ᵇ (NP.<-≤-trans next (NP.*-monoˡ-≤ N (NP.<ᵇ⇒< (x / N) c h))))
    where
    bool-ext : ∀ {a b} → (T a → T b) → (T b → T a) → a ≡ b
    bool-ext {false} {false} _ _ = refl
    bool-ext {false} {true} _ g = ⊥-elim (g tt)
    bool-ext {true} {false} f _ = ⊥-elim (f tt)
    bool-ext {true} {true} _ _ = refl
    next : x < suc (x / N) * N
    next = subst (_< suc (x / N) * N) (sym (m≡m%n+[m/n]*n x N)) (NP.+-monoˡ-< ((x / N) * N) (m%n<n x N))

  split : ∀ q c → indicator (q <ᵇ c) + indicator (q ≡ᵇ c) ≡ indicator (q <ᵇ suc c)
  split zero zero = refl
  split zero (suc c) = refl
  split (suc q) zero = refl
  split (suc q) (suc c) = split q c

-- below(cN) + preimages c = below((c+1)N).
fiber : ∀ c → below (c * N) N + preimages c ≡ below (suc c * N) N
fiber c = count-+ (λ r → r * m <ᵇ c * N) (λ r → (r * m) / N ≡ᵇ c) (λ r → r * m <ᵇ suc c * N) N (λ r → trans (cong (λ b → indicator b + indicator ((r * m) / N ≡ᵇ c)) (lt-div (r * m) c))
  (trans (split ((r * m) / N) c) (cong indicator (sym (lt-div (r * m) (suc c))))))

module _ (c : ℕ) (c<m : c < m) where

  private
    q = N / m
    A = below (c * N) N
    B = below (suc c * N) N
    F = preimages c

    bounds-A = below-bounds N (c * N) (subst (c * N ≤_) (NP.*-comm m N) (NP.*-monoˡ-≤ N (NP.<⇒≤ c<m)))
    bounds-B = below-bounds N (suc c * N) (subst (suc c * N ≤_) (NP.*-comm m N) (NP.*-monoˡ-≤ N c<m))

    -- B·m = A·m + F·m.
    Bm : B * m ≡ A * m + F * m
    Bm = trans (cong (_* m) (sym (fiber c))) (NP.*-distribʳ-+ m A F)

    a1 = proj₁ bounds-A
    a2 = proj₂ bounds-A
    b1 = proj₁ bounds-B
    b2 = proj₂ bounds-B

  upper : F ≤ suc q
  upper = NP.≤-pred (NP.*-cancelʳ-< m F (suc (suc q)) Fm<)
    where
    -- F·m + c·N ≤ F·m + A·m = B·m < (c+1)·N + m.
    step₁ : F * m + c * N < N + c * N + m
    step₁ = NP.≤-<-trans (NP.+-monoʳ-≤ (F * m) a1)
      (subst (_< N + c * N + m) (trans Bm (NP.+-comm (A * m) (F * m))) b2)
    Fm<N+m : F * m < N + m
    Fm<N+m = NP.+-cancelʳ-< (c * N) (F * m) (N + m) (subst (F * m + c * N <_) (shuffle N (c * N) m) step₁)
      where
      shuffle : ∀ a b d → a + b + d ≡ (a + d) + b
      shuffle = solve-∀
    N<sq : N < suc q * m
    N<sq = subst (_< suc q * m) (sym (m≡m%n+[m/n]*n N m)) (NP.+-monoˡ-< (q * m) (m%n<n N m))
    Fm< : F * m < suc (suc q) * m
    Fm< = NP.<-trans Fm<N+m (subst (N + m <_) (NP.+-comm (suc q * m) m) (NP.+-monoˡ-< m N<sq))

  lower : q ≤ F
  lower = NP.≤-pred (NP.*-cancelʳ-< m q (suc F) (NP.≤-<-trans (m/n*n≤m N m) N<sFm))
    where
    -- N + c·N ≤ B·m = A·m + F·m < c·N + m + F·m.
    step₂ : N + c * N < c * N + m + F * m
    step₂ = NP.≤-<-trans b1 (subst (_< c * N + m + F * m) (sym Bm) (NP.+-monoˡ-< (F * m) a2))
    N<sFm : N < suc F * m
    N<sFm = NP.+-cancelʳ-< (c * N) N (suc F * m) (subst (N + c * N <_) (shuffle (c * N) m (F * m)) step₂)
      where
      shuffle : ∀ a b d → a + b + d ≡ (b + d) + a
      shuffle = solve-∀
