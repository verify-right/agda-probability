{-# OPTIONS --safe --without-K #-}
-- Signed overlap counts (Krawtchouk values). For a word x of weight A
-- and length n = A + m,
--   K(A, m, B) = Σ_{|v| = B} (−1)^{|x ∧ v|}
-- is the coefficient of z^B in (1 − z)^A (1 + z)^m, and
-- K = C(n, B) − 2·odd-terms n A B, the numerator of the parity bias
-- (`ParityBias.bias-num`). With F = (1 − z)^A (1 + z)^m,
-- (1 − z²)F′ = ((m − A) − (m + A)z)F gives the three-term recurrence
--   (B + 2)K_{B+2} − B·K_B = (m − A)K_{B+1} − (m + A)K_B   (`three-term`),
--   K₁ = m − A                                              (`first`).
-- Reference: MacWilliams–Sloane, *The Theory of Error-Correcting Codes*,
-- 1977, Ch. 5, §7 (Krawtchouk polynomials, Theorem 17 recurrences).
-- For every word x, Σ_{|v| = B} (−1)^{|x ∧ v|} = K(|x|, n − |x|, B)
-- (`character`): a uniform weight-B word R has E[(−1)^⟨x,R⟩] = K_B(|x|)/C(n, B).
module Probability.Krawtchouk where

open import Data.Bool.Base using (Bool; true; false; not; if_then_else_; _∧_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; common; vectors; cons; odd)
open import Probability.ParityBias using (prefix)

sgn : Bool → ℤ
sgn false = 1ℤ
sgn true = - 1ℤ

Σ : ∀ {X : Set} → (X → ℤ) → List X → ℤ
Σ f [] = 0ℤ
Σ f (x ∷ xs) = f x + Σ f xs

signed : ∀ {n} → Vector n → ℕ → ℤ
signed {n} x B = Σ (λ v → if weight v ≡ᵇ B then sgn (odd (common x v)) else 0ℤ) (vectors n)

private
  Σ-++ : ∀ {X : Set} (f : X → ℤ) xs ys → Σ f (xs ++ ys) ≡ Σ f xs + Σ f ys
  Σ-++ f [] ys = sym (ZP.+-identityˡ _)
  Σ-++ f (x ∷ xs) ys = trans (cong (λ t → f x + t) (Σ-++ f xs ys)) (sym (ZP.+-assoc (f x) _ _))

  Σ-map : ∀ {X Y : Set} (f : Y → ℤ) (g : X → Y) xs → Σ f (map g xs) ≡ Σ (λ x → f (g x)) xs
  Σ-map f g [] = refl
  Σ-map f g (x ∷ xs) = cong (λ t → f (g x) + t) (Σ-map f g xs)

  Σ-cong : ∀ {X : Set} {f g : X → ℤ} → (∀ x → f x ≡ g x) → ∀ xs → Σ f xs ≡ Σ g xs
  Σ-cong e [] = refl
  Σ-cong e (x ∷ xs) = cong₂ _+_ (e x) (Σ-cong e xs)

  Σ-neg : ∀ {X : Set} (f : X → ℤ) xs → Σ (λ x → - f x) xs ≡ - Σ f xs
  Σ-neg f [] = refl
  Σ-neg f (x ∷ xs) = trans (cong (λ t → - f x + t) (Σ-neg f xs)) (sym (ZP.neg-distrib-+ (f x) (Σ f xs)))

  Σ-zero : ∀ {X : Set} xs → Σ {X} (λ _ → 0ℤ) xs ≡ 0ℤ
  Σ-zero [] = refl
  Σ-zero (x ∷ xs) = trans (ZP.+-identityˡ _) (Σ-zero xs)

  sgn-not : ∀ b → sgn (not b) ≡ - sgn b
  sgn-not false = refl
  sgn-not true = refl

  split : ∀ {n} (f : Vector (suc n) → ℤ) → Σ f (vectors (suc n)) ≡ Σ (λ u → f (cons false u)) (vectors n) + Σ (λ u → f (cons true u)) (vectors n)
  split {n} f = trans (Σ-++ f (map (cons false) (vectors n)) (map (cons true) (vectors n))) (cong₂ _+_ (Σ-map f (cons false) (vectors n)) (Σ-map f (cons true) (vectors n)))

-- Recursions over the first coordinate.
signed-zero : ∀ {n} (x : Vector n) a → signed (cons a x) 0 ≡ signed x 0
signed-zero {n} x true = trans (split (λ v → if weight v ≡ᵇ 0 then sgn (odd (common (cons true x) v)) else 0ℤ)) (trans (cong (λ t → signed x 0 + t) (Σ-zero (vectors n))) (ZP.+-identityʳ _))
signed-zero {n} x false = trans (split (λ v → if weight v ≡ᵇ 0 then sgn (odd (common (cons false x) v)) else 0ℤ)) (trans (cong (λ t → signed x 0 + t) (Σ-zero (vectors n))) (ZP.+-identityʳ _))

signed-out : ∀ {n} (x : Vector n) B → signed (cons false x) (suc B) ≡ signed x (suc B) + signed x B
signed-out x B = split (λ v → if weight v ≡ᵇ suc B then sgn (odd (common (cons false x) v)) else 0ℤ)

signed-in : ∀ {n} (x : Vector n) B → signed (cons true x) (suc B) ≡ signed x (suc B) - signed x B
signed-in {n} x B = trans (split (λ v → if weight v ≡ᵇ suc B then sgn (odd (common (cons true x) v)) else 0ℤ)) (cong (λ t → signed x (suc B) + t) (trans (Σ-cong pt (vectors n)) (Σ-neg (λ v → if weight v ≡ᵇ B then sgn (odd (common (x) v)) else 0ℤ) (vectors n))))
  where
  pt : ∀ u → (if weight u ≡ᵇ B then sgn (odd (suc (common x u))) else 0ℤ) ≡ - (if weight u ≡ᵇ B then sgn (odd (common x u)) else 0ℤ)
  pt u with weight u ≡ᵇ B
  ... | true = sgn-not (odd (common x u))
  ... | false = refl

------------------------------------------------------------------------
-- K(A, m, B).

K : ℕ → ℕ → ℕ → ℤ
K A m B = signed (prefix A (A ℕ.+ m)) B

K-empty : ∀ B → K 0 0 B ≡ (if B ≡ᵇ 0 then 1ℤ else 0ℤ)
K-empty zero = refl
K-empty (suc B) = refl

K-zero : ∀ A m → K A m 0 ≡ 1ℤ
K-zero zero zero = refl
K-zero zero (suc m) = trans (signed-zero (prefix 0 m) false) (K-zero 0 m)
K-zero (suc A) m = trans (signed-zero (prefix A (A ℕ.+ m)) true) (K-zero A m)

K-out : ∀ m B → K 0 (suc m) (suc B) ≡ K 0 m (suc B) + K 0 m B
K-out m B = signed-out (prefix 0 m) B

K-in : ∀ A m B → K (suc A) m (suc B) ≡ K A m (suc B) - K A m B
K-in A m B = signed-in (prefix A (A ℕ.+ m)) B

private
  -- a = b from a − b = d₁ + d₂ with d₁ = d₂ = 0.
  diffs : ∀ a b c₁ d₁ c₂ d₂ → a - b ≡ (c₁ - d₁) + (c₂ - d₂) → c₁ ≡ d₁ → c₂ ≡ d₂ → a ≡ b
  diffs a b c₁ d₁ c₂ d₂ e refl refl = trans (sym (ZP.+-identityʳ a)) (trans (cong (λ t → a + t) (sym (ZP.+-inverseˡ b))) (trans (sym (ZP.+-assoc a (- b) b))
    (trans (cong (_+ b) (trans e (cong₂ _+_ (ZP.+-inverseʳ c₁) (ZP.+-inverseʳ c₂)))) (ZP.+-identityˡ b))))

-- K₁ = m − A.
first : ∀ A m → K A m 1 ≡ + m - + A
first zero zero = refl
first zero (suc m) = trans (K-out m 0) (trans (cong₂ _+_ (first 0 m) (K-zero 0 m)) (re m))
  where
  re : ∀ m → + m - + 0 + 1ℤ ≡ + suc m - + 0
  re m = trans (cong (_+ 1ℤ) (ZP.+-identityʳ (+ m))) (trans (ZP.+-comm (+ m) 1ℤ) (sym (ZP.+-identityʳ (+ suc m))))
first (suc A) m = trans (K-in A m 0) (trans (cong₂ _-_ (first A m) (K-zero A m)) (re (+ m) (+ A)))
  where
  re : ∀ m a → m - a - 1ℤ ≡ m - (1ℤ + a)
  re = solve-∀

------------------------------------------------------------------------
-- The three-term recurrence.

Recurrence : ℕ → ℕ → ℕ → Set
Recurrence A m B = + suc (suc B) * K A m (suc (suc B)) - + B * K A m B ≡ (+ m - + A) * K A m (suc B) - (+ m + + A) * K A m B

private
  diffs⁻ : ∀ a b c₁ d₁ c₂ d₂ → a - b ≡ (c₁ - d₁) - (c₂ - d₂) → c₁ ≡ d₁ → c₂ ≡ d₂ → a ≡ b
  diffs⁻ a b c₁ d₁ c₂ d₂ e p q = diffs a b c₁ d₁ (- c₂) (- d₂) (trans e (cong ((c₁ - d₁) +_′) (ZP.neg-distrib-+ c₂ (- d₂)))) p (cong -_ q)
    where
    _+_′ : ℤ → ℤ → ℤ
    _+_′ = _+_
    infixl 6 _+_′

  pos+ : ∀ k b → + (k ℕ.+ b) ≡ + k + + b
  pos+ k b = ZP.pos-+ k b

  -- Steps in terms of the coefficients F at indices B + 2, B + 1, B, B − 1.
  out-step : ∀ b M a f₂ f₁ f₀ f₋ →
    (b + + 3) * f₂ - (b + 1ℤ) * f₀ ≡ (M - a) * f₁ - (M + a) * f₀ →
    (b + + 2) * f₁ - b * f₋ ≡ (M - a) * f₀ - (M + a) * f₋ →
    (b + + 3) * (f₂ + f₁) - (b + 1ℤ) * (f₀ + f₋) ≡ ((M + 1ℤ) - a) * (f₁ + f₀) - ((M + 1ℤ) + a) * (f₀ + f₋)
  out-step b M a f₂ f₁ f₀ f₋ h₁ h₂ = diffs _ _ _ _ _ _ (id b M a f₂ f₁ f₀ f₋) h₁ h₂
    where
    id : ∀ b M a f₂ f₁ f₀ f₋ →
      ((b + + 3) * (f₂ + f₁) - (b + 1ℤ) * (f₀ + f₋)) - (((M + 1ℤ) - a) * (f₁ + f₀) - ((M + 1ℤ) + a) * (f₀ + f₋))
      ≡ (((b + + 3) * f₂ - (b + 1ℤ) * f₀) - ((M - a) * f₁ - (M + a) * f₀)) + (((b + + 2) * f₁ - b * f₋) - ((M - a) * f₀ - (M + a) * f₋))
    id = solve-∀

  in-step : ∀ b M a f₂ f₁ f₀ f₋ →
    (b + + 3) * f₂ - (b + 1ℤ) * f₀ ≡ (M - a) * f₁ - (M + a) * f₀ →
    (b + + 2) * f₁ - b * f₋ ≡ (M - a) * f₀ - (M + a) * f₋ →
    (b + + 3) * (f₂ - f₁) - (b + 1ℤ) * (f₀ - f₋) ≡ (M - (a + 1ℤ)) * (f₁ - f₀) - (M + (a + 1ℤ)) * (f₀ - f₋)
  in-step b M a f₂ f₁ f₀ f₋ h₁ h₂ = diffs⁻ _ _ _ _ _ _ (id b M a f₂ f₁ f₀ f₋) h₁ h₂
    where
    id : ∀ b M a f₂ f₁ f₀ f₋ →
      ((b + + 3) * (f₂ - f₁) - (b + 1ℤ) * (f₀ - f₋)) - ((M - (a + 1ℤ)) * (f₁ - f₀) - (M + (a + 1ℤ)) * (f₀ - f₋))
      ≡ (((b + + 3) * f₂ - (b + 1ℤ) * f₀) - ((M - a) * f₁ - (M + a) * f₀)) - (((b + + 2) * f₁ - b * f₋) - ((M - a) * f₀ - (M + a) * f₋))
    id = solve-∀

  -- B = 0, using K₀ = 1 and K₁ = m − A.
  out-base : ∀ M a f₂ f₁ →
    + 2 * f₂ - 0ℤ * 1ℤ ≡ (M - a) * f₁ - (M + a) * 1ℤ → f₁ ≡ M - a →
    + 2 * (f₂ + f₁) - 0ℤ * 1ℤ ≡ ((M + 1ℤ) - a) * (f₁ + 1ℤ) - ((M + 1ℤ) + a) * 1ℤ
  out-base M a f₂ f₁ h₁ h₂ = diffs _ _ _ _ _ _ (id M a f₂ f₁) h₁ h₂
    where
    id : ∀ M a f₂ f₁ → (+ 2 * (f₂ + f₁) - 0ℤ * 1ℤ) - (((M + 1ℤ) - a) * (f₁ + 1ℤ) - ((M + 1ℤ) + a) * 1ℤ)
      ≡ ((+ 2 * f₂ - 0ℤ * 1ℤ) - ((M - a) * f₁ - (M + a) * 1ℤ)) + (f₁ - (M - a))
    id = solve-∀

  in-base : ∀ M a f₂ f₁ →
    + 2 * f₂ - 0ℤ * 1ℤ ≡ (M - a) * f₁ - (M + a) * 1ℤ → f₁ ≡ M - a →
    + 2 * (f₂ - f₁) - 0ℤ * 1ℤ ≡ (M - (a + 1ℤ)) * (f₁ - 1ℤ) - (M + (a + 1ℤ)) * 1ℤ
  in-base M a f₂ f₁ h₁ h₂ = diffs⁻ _ _ _ _ _ _ (id M a f₂ f₁) h₁ h₂
    where
    id : ∀ M a f₂ f₁ → (+ 2 * (f₂ - f₁) - 0ℤ * 1ℤ) - ((M - (a + 1ℤ)) * (f₁ - 1ℤ) - (M + (a + 1ℤ)) * 1ℤ)
      ≡ ((+ 2 * f₂ - 0ℤ * 1ℤ) - ((M - a) * f₁ - (M + a) * 1ℤ)) - (f₁ - (M - a))
    id = solve-∀

private
  c-suc : ∀ k → + suc k ≡ + k + 1ℤ
  c-suc k = trans (pos+ 1 k) (ZP.+-comm 1ℤ (+ k))
  c-2 : ∀ k → + suc (suc k) ≡ + k + + 2
  c-2 k = trans (pos+ 2 k) (ZP.+-comm (+ 2) (+ k))
  c-3 : ∀ k → + suc (suc (suc k)) ≡ + k + + 3
  c-3 k = trans (pos+ 3 k) (ZP.+-comm (+ 3) (+ k))

  assemble : ∀ {L R L′ R′ : ℤ} → L ≡ L′ → R ≡ R′ → L′ ≡ R′ → L ≡ R
  assemble refl refl e = e

  -- Recurrence at B′ + 1 and B′ in step form.
  form₁ : ∀ A m B′ → Recurrence A m (suc B′) →
    (+ B′ + + 3) * K A m (3 ℕ.+ B′) - (+ B′ + 1ℤ) * K A m (suc B′) ≡ (+ m - + A) * K A m (2 ℕ.+ B′) - (+ m + + A) * K A m (suc B′)
  form₁ A m B′ e = trans (sym (cong₂ (λ p q → p * K A m (3 ℕ.+ B′) - q * K A m (suc B′)) (c-3 B′) (c-suc B′))) e

  form₂ : ∀ A m B′ → Recurrence A m B′ →
    (+ B′ + + 2) * K A m (2 ℕ.+ B′) - + B′ * K A m B′ ≡ (+ m - + A) * K A m (suc B′) - (+ m + + A) * K A m B′
  form₂ A m B′ e = trans (sym (cong (λ p → p * K A m (2 ℕ.+ B′) - + B′ * K A m B′) (c-2 B′))) e

three-term : ∀ A m B → Recurrence A m B
three-term zero zero zero = refl
three-term zero zero (suc B) = eq (+ suc (suc (suc B))) (+ suc B)
  where
  eq : ∀ p q → p * 0ℤ - q * 0ℤ ≡ (+ 0 - + 0) * 0ℤ - (+ 0 + + 0) * 0ℤ
  eq = solve-∀
three-term zero (suc m) zero =
  assemble (cong (λ g → + 2 * g - 0ℤ * K 0 (suc m) 0) (K-out m 1)) refl
    (assemble (cong (λ g → + 2 * (K 0 m 2 + K 0 m 1) - 0ℤ * g) (K-zero 0 (suc m)))
              (cong₂ (λ p g → (p - + 0) * g - (p + + 0) * K 0 (suc m) 0) (c-suc m) (trans (K-out m 0) (cong (λ t → K 0 m 1 + t) (K-zero 0 m)))) 
      (assemble refl (cong (λ g → ((+ m + 1ℤ) - + 0) * (K 0 m 1 + 1ℤ) - ((+ m + 1ℤ) + + 0) * g) (K-zero 0 (suc m)))
        (out-base (+ m) (+ 0) (K 0 m 2) (K 0 m 1)
          (trans (cong (λ g → + 2 * K 0 m 2 - 0ℤ * g) (sym (K-zero 0 m))) (trans (three-term 0 m 0) (cong (λ g → (+ m - + 0) * K 0 m 1 - (+ m + + 0) * g) (K-zero 0 m))))
          (first 0 m))))
three-term zero (suc m) (suc B) =
  assemble (cong₂ (λ p q → p - q) (cong₂ _*_ (c-3 B) (K-out m (2 ℕ.+ B))) (cong₂ _*_ (c-suc B) (K-out m B)))
           (cong₂ (λ p q → p - q) (cong₂ _*_ (cong (_- + 0) (c-suc m)) (K-out m (suc B))) (cong₂ _*_ (cong (_+ + 0) (c-suc m)) (K-out m B)))
    (out-step (+ B) (+ m) (+ 0) (K 0 m (3 ℕ.+ B)) (K 0 m (2 ℕ.+ B)) (K 0 m (suc B)) (K 0 m B)
      (form₁ 0 m B (three-term 0 m (suc B))) (form₂ 0 m B (three-term 0 m B)))
three-term (suc A) m zero =
  assemble (cong (λ g → + 2 * g - 0ℤ * K (suc A) m 0) (K-in A m 1)) refl
    (assemble (cong (λ g → + 2 * (K A m 2 - K A m 1) - 0ℤ * g) (K-zero (suc A) m))
              (cong₂ (λ a g → (+ m - a) * g - (+ m + a) * K (suc A) m 0) (c-suc A) (trans (K-in A m 0) (cong (λ t → K A m 1 - t) (K-zero A m))))
      (assemble refl (cong (λ g → (+ m - (+ A + 1ℤ)) * (K A m 1 - 1ℤ) - (+ m + (+ A + 1ℤ)) * g) (K-zero (suc A) m))
        (in-base (+ m) (+ A) (K A m 2) (K A m 1)
          (trans (cong (λ g → + 2 * K A m 2 - 0ℤ * g) (sym (K-zero A m))) (trans (three-term A m 0) (cong (λ g → (+ m - + A) * K A m 1 - (+ m + + A) * g) (K-zero A m))))
          (first A m))))
three-term (suc A) m (suc B) =
  assemble (cong₂ (λ p q → p - q) (cong₂ _*_ (c-3 B) (K-in A m (2 ℕ.+ B))) (cong₂ _*_ (c-suc B) (K-in A m B)))
           (cong₂ (λ p q → p - q) (cong₂ _*_ (cong (λ t → + m - t) (c-suc A)) (K-in A m (suc B))) (cong₂ _*_ (cong (λ t → + m + t) (c-suc A)) (K-in A m B)))
    (in-step (+ B) (+ m) (+ A) (K A m (3 ℕ.+ B)) (K A m (2 ℕ.+ B)) (K A m (suc B)) (K A m B)
      (form₁ A m B (three-term A m (suc B))) (form₂ A m B (three-term A m B)))

------------------------------------------------------------------------
-- K = C(n, B) − 2·odd-terms n A B.

open import Data.Nat.Base using (_≤_)
open import Probability.FixedWeight using (count; choose; odd-overlap; fixed-weight-count; upto)
open import Probability.ParityMonotone using (odd-terms)
open import Probability.ParityBias using (weight-prefix; zeros-prefix; bias-num)
open import Data.Nat.Base using (_∸_)
import Data.Nat.Properties as NP

private
  [_]ℕ : Bool → ℕ
  [ b ]ℕ = if b then 1 else 0

  Σ-count : ∀ {X : Set} (f : X → ℤ) (p r : X → Bool) → (∀ v → f v + + (2 ℕ.* [ p v ]ℕ) ≡ + [ r v ]ℕ) →
    ∀ xs → Σ f xs + + (2 ℕ.* count p xs) ≡ + count r xs
  Σ-count f p r pt [] = refl
  Σ-count f p r pt (v ∷ xs) =
    trans (cong (λ t → Σ f (v ∷ xs) + t) (trans (cong +_ (NP.*-distribˡ-+ 2 [ p v ]ℕ (count p xs))) (ZP.pos-+ (2 ℕ.* [ p v ]ℕ) (2 ℕ.* count p xs))))
      (trans (sw (f v) (Σ f xs) (+ (2 ℕ.* [ p v ]ℕ)) (+ (2 ℕ.* count p xs)))
        (trans (cong₂ _+_ (pt v) (Σ-count f p r pt xs)) (sym (ZP.pos-+ [ r v ]ℕ (count r xs)))))
    where
    sw : ∀ a b c d → a + b + (c + d) ≡ (a + c) + (b + d)
    sw = solve-∀

signed-count : ∀ A m B → A ≤ A ℕ.+ m →
  K A m B + + (2 ℕ.* odd-terms (A ℕ.+ m) A B) ≡ + choose (A ℕ.+ m) B
signed-count A m B A≤n =
  trans (cong (λ t → K A m B + + (2 ℕ.* t)) (sym odd-eq))
    (trans (Σ-count _ p r pt (vectors n)) (cong +_ (fixed-weight-count n B)))
  where
  n = A ℕ.+ m
  x = prefix A n
  p r : Vector n → Bool
  p v = (weight v ≡ᵇ B) ∧ odd (common x v)
  r v = weight v ≡ᵇ B
  pt : ∀ v → (if weight v ≡ᵇ B then sgn (odd (common x v)) else 0ℤ) + + (2 ℕ.* [ p v ]ℕ) ≡ + [ r v ]ℕ
  pt v with weight v ≡ᵇ B
  ... | false = refl
  ... | true with odd (common x v)
  ...   | true = refl
  ...   | false = refl
  odd-eq : count p (vectors n) ≡ odd-terms n A B
  odd-eq = trans (odd-overlap x B) (cong₂ (λ a z → upto (λ j → if odd j then choose a j ℕ.* choose z (B ∸ j) else 0) B) (weight-prefix A n A≤n) (zeros-prefix A n A≤n))

-- Under 2·odd-terms ≤ C(n, B), K is the bias numerator.
K-bias : ∀ A m B → 2 ℕ.* odd-terms (A ℕ.+ m) A B ≤ choose (A ℕ.+ m) B → K A m B ≡ + bias-num (A ℕ.+ m) A B
K-bias A m B le = cancel (K A m B) (+ bias-num n A B) (+ (2 ℕ.* O))
  (trans (signed-count A m B (NP.m≤m+n A m)) (trans (cong +_ (sym (trans (NP.+-comm (C ∸ 2 ℕ.* O) (2 ℕ.* O)) (NP.m+[n∸m]≡n le)))) (ZP.pos-+ (C ∸ 2 ℕ.* O) (2 ℕ.* O))))
  where
  n = A ℕ.+ m
  O = odd-terms n A B
  C = choose n B
  cancel : ∀ a b c → a + c ≡ b + c → a ≡ b
  cancel a b c e = trans (sym (id a c)) (trans (cong (λ t → t - c) e) (id b c))
    where
    id : ∀ x c → x + c - c ≡ x
    id = solve-∀

------------------------------------------------------------------------
-- The character law for every test vector.

open import Probability.FixedWeight using (zeros)
import Data.Fin.Base as Fin

private
  weight+zeros : ∀ {n} (x : Vector n) → weight x ℕ.+ zeros x ≡ n
  weight+zeros {zero} x = refl
  weight+zeros {suc n} x with x Fin.zero
  ... | true = cong suc (weight+zeros (λ i → x (Fin.suc i)))
  ... | false = trans (NP.+-suc _ _) (cong suc (weight+zeros (λ i → x (Fin.suc i))))

-- Σ_{|v|=B} (−1)^{|x ∧ v|} + 2·#{odd overlaps} = C(n, B), for any x.
signed-any : ∀ {n} (x : Vector n) B →
  signed x B + + (2 ℕ.* odd-terms (weight x ℕ.+ zeros x) (weight x) B) ≡ + choose n B
signed-any {n} x B =
  trans (cong (λ t → signed x B + + (2 ℕ.* t)) (sym odd-eq))
    (trans (Σ-count _ p r pt (vectors n)) (cong +_ (fixed-weight-count n B)))
  where
  p r : Vector n → Bool
  p v = (weight v ≡ᵇ B) ∧ odd (common x v)
  r v = weight v ≡ᵇ B
  pt : ∀ v → (if weight v ≡ᵇ B then sgn (odd (common x v)) else 0ℤ) + + (2 ℕ.* [ p v ]ℕ) ≡ + [ r v ]ℕ
  pt v with weight v ≡ᵇ B
  ... | false = refl
  ... | true with odd (common x v)
  ...   | true = refl
  ...   | false = refl
  odd-eq : count p (vectors n) ≡ odd-terms (weight x ℕ.+ zeros x) (weight x) B
  odd-eq = trans (odd-overlap x B)
    (cong (λ z → upto (λ j → if odd j then choose (weight x) j ℕ.* choose z (B ∸ j) else 0) B) (sym (NP.m+n∸m≡n (weight x) (zeros x))))

-- E_{|R| = B}[(−1)^{⟨x, R⟩}]·C(n, B) = K(|x|, n − |x|, B): the signed
-- overlap count depends on x only through its weight.
character : ∀ {n} (x : Vector n) B → signed x B ≡ K (weight x) (zeros x) B
character {n} x B = cancel (signed x B) (K (weight x) (zeros x) B) (+ (2 ℕ.* odd-terms (weight x ℕ.+ zeros x) (weight x) B))
  (trans (signed-any x B) (trans (cong (λ m → + choose m B) (sym (weight+zeros x)))
    (sym (signed-count (weight x) (zeros x) B (NP.m≤m+n (weight x) (zeros x))))))
  where
  cancel : ∀ a b c → a + c ≡ b + c → a ≡ b
  cancel a b c e = trans (sym (id a c)) (trans (cong (λ t → t - c) e) (id b c))
    where
    id : ∀ x c → x + c - c ≡ x
    id = solve-∀
