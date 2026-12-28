{-# OPTIONS --safe --without-K #-}
-- Window lower bound for the product measure of Probability.ProductMoments,
-- in cleared integer form (Lemma 14 of the fermionic state count).
--
-- Let Z = Σ ω be the total weight, A = Z·μ the cleared mean and V = Z²σ² the
-- cleared variance.  If the integer t satisfies 4σ² ≤ t² (that is,
-- 4V ≤ t²Z²), Chebyshev's inequality (Probability.ProductChebyshev) bounds
-- the weight of the subsets with |w − μ| ≥ t by Z/4.  The remaining subsets
-- have w in the window [L, H] when  L + t ≤ μ  and  μ + t ≤ H.  If a weight
-- bound  Ls·ω(S) ≤ cap  holds for every S with w(S) ≥ L, the window carries
-- the weight 3Z/4 and at most (number of S with w(S) ≤ H)·cap/Ls, so
--     3·Z·Ls ≤ 4·cap·#{S : w(S) ≤ H}.
-- Reference: Chebyshev's inequality as Markov's inequality for (w − μ)².
module Probability.ProductWindow where

open import Data.Nat.Base using (zero; suc; z≤n)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; _∷_)
open import Data.Vec.Relation.Unary.All using (All; _∷_)
open import Data.Integer.Base using (ℤ; 0ℤ; 1ℤ; _+_; _*_; _-_; -_; _≤_; _<_; +_; +≤+; nonNegative; positive; +<+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.ProductMoments
open import Probability.ProductChebyshev
open import Arithmetic.GeometricSizing using (0≤+; 0≤*)
open import Arithmetic.IntegerAtLeastOne using (1≤*; 0≤1)

------------------------------------------------------------------------
-- Sums of two functions

sumSub-+ : ∀ n (f g : Vec Bool n → ℤ) → sumSub n (λ S → f S + g S) ≡ sumSub n f + sumSub n g
sumSub-+ zero    f g = refl
sumSub-+ (suc n) f g =
  trans (cong₂ _+_ (sumSub-+ n (λ S → f (true ∷ S)) (λ S → g (true ∷ S)))
                   (sumSub-+ n (λ S → f (false ∷ S)) (λ S → g (false ∷ S))))
        (e (sumSub n (λ S → f (true ∷ S))) (sumSub n (λ S → g (true ∷ S)))
           (sumSub n (λ S → f (false ∷ S))) (sumSub n (λ S → g (false ∷ S))))
  where
  e : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  e = solve-∀

------------------------------------------------------------------------
-- Far and near subsets

-- m if g < T, else 0.
nearW : ℤ → ℤ → ℤ → ℤ
nearW T g m with T ℤ.≤? g
... | yes _ = 0ℤ
... | no  _ = m

pick+near : ∀ T g m → pick T g m + nearW T g m ≡ m
pick+near T g m with T ℤ.≤? g
... | yes _ = ℤ.+-identityʳ m
... | no  _ = ℤ.+-identityˡ m

-- 1 if x ≤ H, else 0.
ind : ℤ → ℤ → ℤ
ind H x with x ℤ.≤? H
... | yes _ = 1ℤ
... | no  _ = 0ℤ

0≤ind : ∀ H x → 0ℤ ≤ ind H x
0≤ind H x with x ℤ.≤? H
... | yes _ = +≤+ z≤n
... | no  _ = ℤ.≤-refl

-- Count of the subsets with w(S) ≤ H.
cnt : ∀ {n} → ℤ → Vec ℤ n → ℤ
cnt {n} H ds = sumSub n (λ S → ind H (w ds S))

------------------------------------------------------------------------
-- Squares

sq-mono : ∀ {x y} → 0ℤ ≤ y → y ≤ x → y * y ≤ x * x
sq-mono {x} {y} py yx =
  ℤ.≤-trans (ℤ.*-monoˡ-≤-nonNeg y {{nonNegative py}} yx)
            (ℤ.*-monoʳ-≤-nonNeg x {{nonNegative (ℤ.≤-trans py yx)}} yx)

sq<⇒< : ∀ {x y} → 0ℤ ≤ y → x * x < y * y → x < y
sq<⇒< py h = ℤ.≰⇒> (λ yx → ℤ.<⇒≱ h (sq-mono py yx))

sq<⇒>neg : ∀ {x y} → 0ℤ ≤ y → x * x < y * y → - y < x
sq<⇒>neg {x} {y} py h = ℤ.≰⇒> bad
  where
  ng : ∀ x → (- x) * (- x) ≡ x * x
  ng = solve-∀
  bad : ¬ (x ≤ - y)
  bad xy = ℤ.<⇒≱ h (ℤ.≤-trans (sq-mono py y≤-x) (ℤ.≤-reflexive (ng x)))
    where y≤-x : y ≤ - x
          y≤-x = ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.neg-involutive y))) (ℤ.neg-mono-≤ xy)

cancelR : ∀ {z} x y → + 1 ≤ z → x * z ≤ y * z → x ≤ y
cancelR {z} x y (+≤+ p) = ℤ.*-cancelʳ-≤-pos x y z {{positive (+<+ p)}}

le-by : ∀ {x y z} → x + z ≡ y → 0ℤ ≤ z → x ≤ y
le-by {x} {y} {z} eq pz =
  ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityʳ x))) (ℤ.≤-trans (ℤ.+-monoʳ-≤ x pz) (ℤ.≤-reflexive eq))

ind-yes : ∀ {H x} → x ≤ H → ind H x ≡ 1ℤ
ind-yes {H} {x} h with x ℤ.≤? H
... | yes _ = refl
... | no ¬h = ⊥-elim (¬h h)

------------------------------------------------------------------------
-- The near subsets lie in the window

module _ {n} (ds us vs : Vec ℤ n) (t L H Ls cap : ℤ) where
  private
    Zt = Z us vs
    At = A ds us vs
    T  = (Zt * t) * (Zt * t)

  -- A subset with squared deviation below T has w between L and H.
  near-window : + 1 ≤ Zt → 0ℤ ≤ t →
    L * Zt + t * Zt ≤ At → At + t * Zt ≤ H * Zt →
    ∀ S → dev² ds us vs S < T → (L ≤ w ds S) × (w ds S ≤ H)
  near-window pZ pt h1 h2 S h = lo , hi
    where
    p0Z : 0ℤ ≤ Zt
    p0Z = ℤ.≤-trans (+≤+ z≤n) pZ
    py : 0ℤ ≤ Zt * t
    py = 0≤* p0Z pt
    lt : Z us vs * w ds S - At < Zt * t
    lt = sq<⇒< py h
    gt : - (Zt * t) < Z us vs * w ds S - At
    gt = sq<⇒>neg py h
    lin1 : ∀ L z t w a → L * z + ((z * w - a - (- (z * t))) + (a - (L * z + t * z))) ≡ w * z
    lin1 = solve-∀
    lin2 : ∀ H z t w a → w * z + ((z * t - (z * w - a)) + (H * z - (a + t * z))) ≡ H * z
    lin2 = solve-∀
    lo : L ≤ w ds S
    lo = cancelR L (w ds S) pZ
           (le-by (lin1 L Zt t (w ds S) At)
              (0≤+ (ℤ.i≤j⇒0≤j-i (ℤ.<⇒≤ gt)) (ℤ.i≤j⇒0≤j-i h1)))
    hi : w ds S ≤ H
    hi = cancelR (w ds S) H pZ
           (le-by (lin2 H Zt t (w ds S) At)
              (0≤+ (ℤ.i≤j⇒0≤j-i (ℤ.<⇒≤ lt)) (ℤ.i≤j⇒0≤j-i h2)))

------------------------------------------------------------------------
-- The window lower bound

-- Ls·(m if g < T else 0) ≤ cap·i  when the window case is covered.
near-bound : ∀ (T g m Ls cap i : ℤ) → 0ℤ ≤ cap * i → (g < T → Ls * m ≤ cap * i) →
             Ls * nearW T g m ≤ cap * i
near-bound T g m Ls cap i p0 h with T ℤ.≤? g
... | yes _ = ℤ.≤-trans (ℤ.≤-reflexive (ℤ.*-zeroʳ Ls)) p0
... | no ¬T = h (ℤ.≰⇒> ¬T)

-- Cleared Lemma 14.  Hypotheses: 4σ² ≤ t² (as 4V ≤ t²Z²), the window
-- [L, H] contains [μ − t, μ + t], and Ls·ω(S) ≤ cap whenever w(S) ≥ L.
window-lower : ∀ {n} (ds us vs : Vec ℤ n) (t L H Ls cap : ℤ) →
  All (0ℤ ≤_) us → All (0ℤ ≤_) vs →
  + 1 ≤ Z us vs → + 1 ≤ t →
  + 4 * V ds us vs ≤ t * t * (Z us vs * Z us vs) →
  L * Z us vs + t * Z us vs ≤ A ds us vs →
  A ds us vs + t * Z us vs ≤ H * Z us vs →
  0ℤ ≤ Ls → 0ℤ ≤ cap →
  (∀ S → L ≤ w ds S → Ls * ω us vs S ≤ cap) →
  + 3 * Z us vs * Ls ≤ + 4 * cap * cnt H ds
window-lower {n} ds us vs t L H Ls cap pu pv pZ pt hV h1 h2 pLs pcap hω =
  ℤ.≤-trans (ℤ.*-monoʳ-≤-nonNeg Ls {{nonNegative pLs}} h3)
    (ℤ.≤-trans (ℤ.≤-reflexive (e5 (sumSub n near) Ls))
      (ℤ.≤-trans (mulˡ {c = + 4} (+≤+ z≤n) sumLe) (ℤ.≤-reflexive (e6 cap (cnt H ds)))))
  where
  Zt = Z us vs
  p0Z : 0ℤ ≤ Zt
  p0Z = ℤ.≤-trans (+≤+ z≤n) pZ
  T = (Zt * t) * (Zt * t)
  near : Vec Bool n → ℤ
  near S = nearW T (dev² ds us vs S) (ω us vs S)
  pT : + 1 ≤ T
  pT = 1≤* (1≤* pZ pt) (1≤* pZ pt)
  mulˡ : ∀ {c x y} → 0ℤ ≤ c → x ≤ y → c * x ≤ c * y
  mulˡ {c} pc xy = ℤ.*-monoˡ-≤-nonNeg c {{nonNegative pc}} xy
  e1 : ∀ f T' → (+ 4 * f) * T' ≡ + 4 * (T' * f)
  e1 = solve-∀
  e2 : ∀ z v → + 4 * (z * v) ≡ z * (+ 4 * v)
  e2 = solve-∀
  e3 : ∀ z t → z * (t * t * (z * z)) ≡ z * ((z * t) * (z * t))
  e3 = solve-∀
  cheb : T * far T ds us vs ≤ Zt * V ds us vs
  cheb = chebyshev T ds us vs pu pv
  hfar : + 4 * far T ds us vs ≤ Zt
  hfar = cancelR (+ 4 * far T ds us vs) Zt pT
    (ℤ.≤-trans (ℤ.≤-reflexive (e1 (far T ds us vs) T))
      (ℤ.≤-trans (mulˡ {c = + 4} (+≤+ z≤n) cheb)
        (ℤ.≤-trans (ℤ.≤-reflexive (e2 Zt (V ds us vs)))
          (ℤ.≤-trans (mulˡ p0Z hV) (ℤ.≤-reflexive (e3 Zt t))))))
  hsplit : Zt ≡ far T ds us vs + sumSub n near
  hsplit = trans (sym (total us vs))
            (trans (sumSub-ext n (λ S → sym (pick+near T (dev² ds us vs S) (ω us vs S))))
                   (sumSub-+ n (λ S → pick T (dev² ds us vs S) (ω us vs S)) near))
  h3' : ∀ z f nn → z ≡ f + nn → + 4 * f ≤ z → + 3 * z ≤ + 4 * nn
  h3' z f nn refl p = le-by {z = f + nn - + 4 * f} (e4 f nn) (ℤ.i≤j⇒0≤j-i p)
    where e4 : ∀ f nn → + 3 * (f + nn) + (f + nn - + 4 * f) ≡ + 4 * nn
          e4 = solve-∀
  h3 : + 3 * Zt ≤ + 4 * sumSub n near
  h3 = h3' Zt (far T ds us vs) (sumSub n near) hsplit hfar
  nb : ∀ S → Ls * near S ≤ cap * ind H (w ds S)
  nb S = near-bound T (dev² ds us vs S) (ω us vs S) Ls cap (ind H (w ds S))
           (0≤* pcap (0≤ind H (w ds S)))
           (λ lt → let lo , hi = near-window ds us vs t L H Ls cap pZ (0≤1 pt) h1 h2 S lt in
                   ℤ.≤-trans (hω S lo)
                     (ℤ.≤-reflexive (trans (sym (ℤ.*-identityʳ cap)) (cong (cap *_) (sym (ind-yes hi))))))
  sumLe : Ls * sumSub n near ≤ cap * cnt H ds
  sumLe = ℤ.≤-trans (ℤ.≤-reflexive (sym (sumSub-scale n Ls near)))
            (ℤ.≤-trans (sumSub-mono n nb) (ℤ.≤-reflexive (sumSub-scale n cap (λ S → ind H (w ds S)))))
  e5 : ∀ nn l → (+ 4 * nn) * l ≡ + 4 * (l * nn)
  e5 = solve-∀
  e6 : ∀ c k → + 4 * (c * k) ≡ + 4 * c * k
  e6 = solve-∀
