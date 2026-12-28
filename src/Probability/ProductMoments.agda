{-# OPTIONS --safe --without-K #-}
-- Moments of a product measure on subsets, in cleared (division-free) form.
--
-- Mode i is occupied with weight uᵢ and empty with weight vᵢ, and carries
-- the value dᵢ.  A subset S (a bit vector) has weight ω(S) = Π(uᵢ or vᵢ)
-- and value w(S) = Σ_{i∈S} dᵢ.  With Z = Π(uᵢ+vᵢ) and the occupation
-- probabilities pᵢ = uᵢ/(uᵢ+vᵢ):
--   Σ ω = Z,   Σ w ω = A = Z·Σ dᵢpᵢ,   Σ w² ω = B,
--   Σ (Z·w − A)² ω = Z·V,   V = Z·B − A² = Z²·Σ dᵢ²pᵢ(1−pᵢ).
-- Reference: variance of a sum of independent Bernoulli variables;
-- e.g. Feller, An Introduction to Probability Theory I, ch. IX.
module Probability.ProductMoments where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Integer.Base using (ℤ; 0ℤ; 1ℤ; _+_; _*_; _-_; _≤_; +_)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.WordSum using (IsWordSum; related; module PairLaws)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {x x' y y' z z'} →
        x ≡ x' → y ≡ y' → z ≡ z' → f x y z ≡ f x' y' z'
cong₃ f refl refl refl = refl

-- Sum of a function over all bit vectors of length n.
sumSub : (n : ℕ) → (Vec Bool n → ℤ) → ℤ
sumSub zero    f = f []
sumSub (suc n) f = sumSub n (λ S → f (true ∷ S)) + sumSub n (λ S → f (false ∷ S))

-- The laws of `sumSub`, from `Algebra.WordSum` with the letters true and false.
private
  sumSub-isWordSum : IsWordSum (CommutativeMonoid.setoid ℤ.+-0-commutativeMonoid) [] _∷_
    (λ _ f → f true + f false) sumSub
  sumSub-isWordSum = record { at-nil = λ _ → refl ; at-cons = λ _ _ → refl }

  module Sub = PairLaws ℤ.+-0-commutativeMonoid (λ _ → true) (λ _ → false) sumSub-isWordSum

sumSub-ext : ∀ n {f g} → (∀ S → f S ≡ g S) → sumSub n f ≡ sumSub n g
sumSub-ext = Sub.cong

sumSub-scale : ∀ n c (f : Vec Bool n → ℤ) → sumSub n (λ S → c * f S) ≡ c * sumSub n f
sumSub-scale n c f = sym (Sub.linear (c *_) (cong (c *_)) (ℤ.*-distribˡ-+ c) n f)

sumSub-lin3 : ∀ n a b c (f g h : Vec Bool n → ℤ) →
  sumSub n (λ S → a * f S + b * g S + c * h S)
  ≡ a * sumSub n f + b * sumSub n g + c * sumSub n h
sumSub-lin3 n a b c f g h =
  trans (Sub.∙-homo n (λ S → a * f S + b * g S) (λ S → c * h S))
    (cong₂ _+_ (trans (Sub.∙-homo n (λ S → a * f S) (λ S → b * g S)) (cong₂ _+_ (sumSub-scale n a f) (sumSub-scale n b g)))
      (sumSub-scale n c h))

sumSub-mono : ∀ n {f g} → (∀ S → f S ≤ g S) → sumSub n f ≤ sumSub n g
sumSub-mono = related ℤ+.setoid ℤ+.setoid sumSub-isWordSum sumSub-isWordSum _≤_ (λ { refl refl h → h })
  (λ _ h → ℤ.+-mono-≤ (h true) (h false))
  where module ℤ+ = CommutativeMonoid ℤ.+-0-commutativeMonoid

------------------------------------------------------------------------
-- Weights, values and the cleared moments

ω : ∀ {n} → Vec ℤ n → Vec ℤ n → Vec Bool n → ℤ
ω []       []       []          = 1ℤ
ω (u ∷ us) (v ∷ vs) (true ∷ S)  = u * ω us vs S
ω (u ∷ us) (v ∷ vs) (false ∷ S) = v * ω us vs S

w : ∀ {n} → Vec ℤ n → Vec Bool n → ℤ
w []       []          = 0ℤ
w (d ∷ ds) (true ∷ S)  = d + w ds S
w (d ∷ ds) (false ∷ S) = w ds S

Z : ∀ {n} → Vec ℤ n → Vec ℤ n → ℤ
Z []       []       = 1ℤ
Z (u ∷ us) (v ∷ vs) = (u + v) * Z us vs

-- A = Σ dᵢ uᵢ Π_{j≠i}(uⱼ+vⱼ)
A : ∀ {n} → Vec ℤ n → Vec ℤ n → Vec ℤ n → ℤ
A []       []       []       = 0ℤ
A (d ∷ ds) (u ∷ us) (v ∷ vs) = d * u * Z us vs + (u + v) * A ds us vs

-- B = Σ w² ω, computed recursively
B : ∀ {n} → Vec ℤ n → Vec ℤ n → Vec ℤ n → ℤ
B []       []       []       = 0ℤ
B (d ∷ ds) (u ∷ us) (v ∷ vs) =
  d * d * u * Z us vs + 2ℤ * d * u * A ds us vs + (u + v) * B ds us vs
  where 2ℤ = + 2

-- V = Z·B − A²
V : ∀ {n} → Vec ℤ n → Vec ℤ n → Vec ℤ n → ℤ
V ds us vs = Z us vs * B ds us vs - A ds us vs * A ds us vs

-- Σ dᵢ² uᵢ vᵢ Π_{j≠i}(uⱼ+vⱼ)²
Vc : ∀ {n} → Vec ℤ n → Vec ℤ n → Vec ℤ n → ℤ
Vc []       []       []       = 0ℤ
Vc (d ∷ ds) (u ∷ us) (v ∷ vs) =
  d * d * u * v * (Z us vs * Z us vs) + ((u + v) * (u + v)) * Vc ds us vs

total : ∀ {n} (us vs : Vec ℤ n) → sumSub n (ω us vs) ≡ Z us vs
total []       []       = refl
total (u ∷ us) (v ∷ vs) =
  trans (cong₂ _+_ (sumSub-scale _ u (ω us vs)) (sumSub-scale _ v (ω us vs)))
        (trans (cong₂ (λ t s → u * t + v * s) (total us vs) (total us vs))
               (e u v (Z us vs)))
  where
  e : ∀ u v z → u * z + v * z ≡ (u + v) * z
  e = solve-∀

moment₁ : ∀ {n} (ds us vs : Vec ℤ n) →
  sumSub n (λ S → w ds S * ω us vs S) ≡ A ds us vs
moment₁ []       []       []       = refl
moment₁ (d ∷ ds) (u ∷ us) (v ∷ vs) =
  trans (cong₂ _+_ (trans (sumSub-ext _ (λ S → pt₁ d u (w ds S) (ω us vs S)))
                          (sumSub-lin3 _ (d * u) u 0ℤ (ω us vs) (λ S → w ds S * ω us vs S) (ω us vs)))
                   (trans (sumSub-ext _ (λ S → pt₂ v (w ds S) (ω us vs S)))
                          (sumSub-scale _ v (λ S → w ds S * ω us vs S))))
        (trans (cong₂ (λ t s → (d * u * t + u * s + 0ℤ * t) + v * s)
                      (total us vs) (moment₁ ds us vs))
               (e d u v (Z us vs) (A ds us vs)))
  where
  pt₁ : ∀ d u x y → (d + x) * (u * y) ≡ (d * u) * y + u * (x * y) + 0ℤ * y
  pt₁ = solve-∀
  pt₂ : ∀ v x y → x * (v * y) ≡ v * (x * y)
  pt₂ = solve-∀
  e : ∀ d u v z a → (d * u * z + u * a + 0ℤ * z) + v * a ≡ d * u * z + (u + v) * a
  e = solve-∀

moment₂ : ∀ {n} (ds us vs : Vec ℤ n) →
  sumSub n (λ S → w ds S * w ds S * ω us vs S) ≡ B ds us vs
moment₂ []       []       []       = refl
moment₂ (d ∷ ds) (u ∷ us) (v ∷ vs) =
  trans (cong₂ _+_ (trans (sumSub-ext _ (λ S → pt₁ d u (w ds S) (ω us vs S)))
                          (sumSub-lin3 _ (d * d * u) (2ℤ * d * u) u (ω us vs)
                             (λ S → w ds S * ω us vs S) (λ S → w ds S * w ds S * ω us vs S)))
                   (trans (sumSub-ext _ (λ S → pt₂ v (w ds S) (ω us vs S)))
                          (sumSub-scale _ v (λ S → w ds S * w ds S * ω us vs S))))
        (trans (cong₃ (λ t a b → ((d * d * u * t + 2ℤ * d * u * a) + u * b) + v * b)
                      (total us vs) (moment₁ ds us vs) (moment₂ ds us vs))
               (e d u v (Z us vs) (A ds us vs) (B ds us vs)))
  where
  2ℤ = + 2
  pt₁ : ∀ d u x y → (d + x) * (d + x) * (u * y)
        ≡ (d * d * u) * y + (2ℤ * d * u) * (x * y) + u * (x * x * y)
  pt₁ = solve-∀
  pt₂ : ∀ v x y → x * x * (v * y) ≡ v * (x * x * y)
  pt₂ = solve-∀
  e : ∀ d u v z a b →
      ((d * d * u * z + 2ℤ * d * u * a) + u * b) + v * b
      ≡ d * d * u * z + 2ℤ * d * u * a + (u + v) * b
  e = solve-∀
