{-# OPTIONS --safe --without-K #-}
-- Variance identity and Chebyshev inequality for the product measure of
-- Probability.ProductMoments, in cleared integer form.
--
-- With T = t² for an integer t, the weight of the "far" subsets
-- {S : T ≤ (Z·w(S) − A)²} satisfies  T · far ≤ Z · V.
-- Dividing by Z³ gives the usual P(|w − μ| ≥ t/Z) ≤ σ²/(t/Z)² with
-- μ = A/Z, σ² = V/Z².  No square root is formed.
-- Reference: Chebyshev's inequality as Markov's inequality for (w − μ)².
module Probability.ProductChebyshev where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Integer.Base using (ℤ; 0ℤ; 1ℤ; _+_; _*_; _-_; -_; _≤_; +_; -[1+_]; +≤+; nonNegative)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.ProductMoments

-- (Z·w − A)²: the squared deviation, cleared by the common denominator Z.
dev² : ∀ {n} → Vec ℤ n → Vec ℤ n → Vec ℤ n → Vec Bool n → ℤ
dev² ds us vs S = (Z us vs * w ds S - A ds us vs) * (Z us vs * w ds S - A ds us vs)

variance : ∀ {n} (ds us vs : Vec ℤ n) →
  sumSub n (λ S → dev² ds us vs S * ω us vs S) ≡ Z us vs * V ds us vs
variance {n} ds us vs =
  trans (sumSub-ext n (λ S → pt z a (w ds S) (ω us vs S)))
   (trans (sumSub-lin3 n (z * z) (- (+ 2 * z * a)) (a * a) (λ S → w ds S * w ds S * ω us vs S)
             (λ S → w ds S * ω us vs S) (ω us vs))
    (trans (cong₃ (λ m₂ m₁ m₀ → z * z * m₂ + - (+ 2 * z * a) * m₁ + a * a * m₀)
             (moment₂ ds us vs) (moment₁ ds us vs) (total us vs))
           (e z a (B ds us vs))))
  where
  z = Z us vs
  a = A ds us vs
  pt : ∀ z a x y → (z * x - a) * (z * x - a) * y
       ≡ (z * z) * (x * x * y) + (- (+ 2 * z * a)) * (x * y) + (a * a) * y
  pt = solve-∀
  e : ∀ z a b → z * z * b + - (+ 2 * z * a) * a + a * a * z ≡ z * (z * b - a * a)
  e = solve-∀

-- V is Σ dᵢ² uᵢ vᵢ Π_{j≠i}(uⱼ+vⱼ)²  (the cleared Σ dᵢ² pᵢ(1−pᵢ)).
V≡Vc : ∀ {n} (ds us vs : Vec ℤ n) → V ds us vs ≡ Vc ds us vs
V≡Vc []       []       []       = refl
V≡Vc (d ∷ ds) (u ∷ us) (v ∷ vs) =
  trans (e d u v (Z us vs) (A ds us vs) (B ds us vs))
        (cong (λ r → d * d * u * v * (Z us vs * Z us vs) + ((u + v) * (u + v)) * r)
              (V≡Vc ds us vs))
  where
  e : ∀ d u v z a b →
      (u + v) * z * (d * d * u * z + + 2 * d * u * a + (u + v) * b)
        - (d * u * z + (u + v) * a) * (d * u * z + (u + v) * a)
      ≡ d * d * u * v * (z * z) + ((u + v) * (u + v)) * (z * b - a * a)
  e = solve-∀

0≤sq : ∀ x → 0ℤ ≤ x * x
0≤sq (+ n)      = ℤ.≤-trans (+≤+ z≤n) (ℤ.≤-reflexive (sym (ℤ.pos-distrib-* n n)))
0≤sq -[1+ n ]   = +≤+ z≤n

0≤ω : ∀ {n} {us vs : Vec ℤ n} → All (0ℤ ≤_) us → All (0ℤ ≤_) vs →
      ∀ S → 0ℤ ≤ ω us vs S
0≤ω {us = []}     {[]}     []         []         []          = +≤+ z≤n
0≤ω {us = u ∷ us} {v ∷ vs} (pu ∷ pus) (pv ∷ pvs) (true ∷ S)  =
  ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.*-zeroʳ u)))
            (ℤ.*-monoˡ-≤-nonNeg u {{nonNegative pu}} (0≤ω pus pvs S))
0≤ω {us = u ∷ us} {v ∷ vs} (pu ∷ pus) (pv ∷ pvs) (false ∷ S) =
  ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.*-zeroʳ v)))
            (ℤ.*-monoˡ-≤-nonNeg v {{nonNegative pv}} (0≤ω pus pvs S))

-- m if T ≤ g, else 0.
pick : ℤ → ℤ → ℤ → ℤ
pick T g m with T ℤ.≤? g
... | yes _ = m
... | no  _ = 0ℤ

pick-≤ : ∀ T g m → 0ℤ ≤ m → 0ℤ ≤ g → T * pick T g m ≤ g * m
pick-≤ T g m 0≤m 0≤g with T ℤ.≤? g
... | yes T≤g = ℤ.*-monoʳ-≤-nonNeg m {{nonNegative 0≤m}} T≤g
... | no  _   = ℤ.≤-trans (ℤ.≤-reflexive (ℤ.*-zeroʳ T))
                  (ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.*-zeroʳ g)))
                    (ℤ.*-monoˡ-≤-nonNeg g {{nonNegative 0≤g}} 0≤m))

-- Weight of the subsets whose cleared squared deviation is at least T.
far : ∀ {n} → ℤ → Vec ℤ n → Vec ℤ n → Vec ℤ n → ℤ
far {n} T ds us vs = sumSub n (λ S → pick T (dev² ds us vs S) (ω us vs S))

-- Chebyshev, cleared: T · far ≤ Z · V.
chebyshev : ∀ {n} (T : ℤ) (ds us vs : Vec ℤ n) →
  All (0ℤ ≤_) us → All (0ℤ ≤_) vs →
  T * far T ds us vs ≤ Z us vs * V ds us vs
chebyshev {n} T ds us vs pu pv =
  ℤ.≤-trans (ℤ.≤-reflexive (sym (sumSub-scale n T (λ S → pick T (dev² ds us vs S) (ω us vs S)))))
   (ℤ.≤-trans (sumSub-mono n (λ S → pick-≤ T (dev² ds us vs S) (ω us vs S) (0≤ω pu pv S) (0≤sq (Z us vs * w ds S - A ds us vs))))
              (ℤ.≤-reflexive (variance ds us vs)))
