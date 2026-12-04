{-# OPTIONS --safe --without-K #-}
-- Characters of events over finite sample lists, and the moments of the
-- weight of a random word from them.
--
-- χ(p) = Σ_x (−1)^{[p x]} ∈ ℤ, so χ(p) + 2·#{x : p x} = #xs (`χ-count`).
-- `xor-character`: on the product of two sample lists, the character of
-- p(s) ⊕ q(t) is χ(p)·χ(q): independent bits multiply characters.
-- For a random word f over xs (`moments`):
--   2·Σ_x |f x|  = n·#xs − Σ_i χ(f_i),
--   4·Σ_x |f x|² = n²·#xs − 2n·Σ_i χ(f_i) + Σ_i Σ_j χ(f_i ⊕ f_j).
module Probability.Characters where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; not; _xor_; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; length; map; _++_; cartesianProduct)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; count; total)

-- (−1)^{[b]}.
sign : Bool → ℤ
sign true = - + 1
sign false = + 1

χ : ∀ {A : Set} → (A → Bool) → List A → ℤ
χ p [] = + 0
χ p (x ∷ xs) = sign (p x) + χ p xs

sign-xor : ∀ a b → sign (a xor b) ≡ sign a * sign b
sign-xor false false = refl
sign-xor false true = refl
sign-xor true false = refl
sign-xor true true = refl

χ-count : ∀ {A : Set} (p : A → Bool) xs → χ p xs + + 2 * + count p xs ≡ + length xs
χ-count p [] = refl
χ-count p (x ∷ xs) =
  trans (cong (λ c → (sign (p x) + χ p xs) + + 2 * c) (ZP.pos-+ (if p x then 1 else 0) (count p xs)))
    (trans (rearrange (sign (p x)) (χ p xs) (+ (if p x then 1 else 0)) (+ count p xs))
      (trans (cong₂ _+_ (bit (p x)) (χ-count p xs)) (sym (ZP.pos-+ 1 (length xs)))))
  where
  rearrange : ∀ s c b k → (s + c) + + 2 * (b + k) ≡ (s + + 2 * b) + (c + + 2 * k)
  rearrange = solve-∀
  bit : ∀ b → sign b + + 2 * + (if b then 1 else 0) ≡ + 1
  bit true = refl
  bit false = refl

χ-++ : ∀ {A : Set} (p : A → Bool) xs ys → χ p (xs ++ ys) ≡ χ p xs + χ p ys
χ-++ p [] ys = sym (ZP.+-identityˡ (χ p ys))
χ-++ p (x ∷ xs) ys = trans (cong (λ u → sign (p x) + u) (χ-++ p xs ys)) (sym (ZP.+-assoc (sign (p x)) (χ p xs) (χ p ys)))

χ-map : ∀ {A B : Set} (p : B → Bool) (f : A → B) xs → χ p (map f xs) ≡ χ (λ x → p (f x)) xs
χ-map p f [] = refl
χ-map p f (x ∷ xs) = cong (λ u → sign (p (f x)) + u) (χ-map p f xs)

χ-cong : ∀ {A : Set} {p q : A → Bool} → (∀ x → p x ≡ q x) → ∀ xs → χ p xs ≡ χ q xs
χ-cong e [] = refl
χ-cong e (x ∷ xs) = cong₂ _+_ (cong sign (e x)) (χ-cong e xs)

-- Fixing the first bit multiplies by its sign.
χ-fixed : ∀ {B : Set} a (q : B → Bool) ys → χ (λ t → a xor q t) ys ≡ sign a * χ q ys
χ-fixed a q [] = sym (ZP.*-zeroʳ (sign a))
χ-fixed a q (y ∷ ys) = trans (cong₂ _+_ (sign-xor a (q y)) (χ-fixed a q ys)) (sym (ZP.*-distribˡ-+ (sign a) (sign (q y)) (χ q ys)))

-- Independent bits multiply characters.
xor-character : ∀ {A B : Set} (p : A → Bool) (q : B → Bool) xs ys →
  χ (λ st → p (proj₁ st) xor q (proj₂ st)) (cartesianProduct xs ys) ≡ χ p xs * χ q ys
xor-character p q [] ys = refl
xor-character p q (x ∷ xs) ys =
  trans (χ-++ _ (map (x ,_) ys) (cartesianProduct xs ys))
    (trans (cong₂ _+_ (trans (χ-map _ (x ,_) ys) (χ-fixed (p x) q ys)) (xor-character p q xs ys))
      (sym (ZP.*-distribʳ-+ (χ q ys) (sign (p x)) (χ p xs))))

------------------------------------------------------------------------
-- Moments of the weight of a random word.

open import Probability.FixedWeight using (count-total; total-cong)
open import Probability.WordMoments using (pair-count; weight-sum; weight-square; total-sum)
import Algebra.Properties.Semiring.Sum NP.+-*-semiring as ΣN
import Algebra.Properties.Semiring.Sum ZP.+-*-semiring as ΣZ

-- 2·#{p} = #xs − χ(p).
twice-count : ∀ {A : Set} (p : A → Bool) xs → + 2 * + count p xs ≡ + length xs - χ p xs
twice-count p xs = trans (sym (cancel (χ p xs) (+ 2 * + count p xs))) (cong (_- χ p xs) (χ-count p xs))
  where
  cancel : ∀ c t → (c + t) - c ≡ t
  cancel = solve-∀

-- 4·#{p ∧ q} = #xs − χ(p) − χ(q) + χ(p ⊕ q).
pair-character : ∀ {A : Set} (p q : A → Bool) xs →
  + 4 * + count (λ x → p x ∧ q x) xs ≡ + length xs - χ p xs - χ q xs + χ (λ x → p x xor q x) xs
pair-character p q xs =
  trans (quadruple (+ a) (+ x) (+ count p xs) (+ count q xs) lifted)
    (trans (cong₃ (twice-count p xs) (twice-count q xs) (twice-count (λ y → p y xor q y) xs))
      (tidy (+ length xs) (χ p xs) (χ q xs) (χ (λ y → p y xor q y) xs)))
  where
  a = count (λ y → p y ∧ q y) xs
  x = count (λ y → p y xor q y) xs
  -- 2a + x = #p + #q, read in ℤ.
  lifted : + 2 * + a + + x ≡ + count p xs + + count q xs
  lifted = trans (cong (_+ + x) (sym (ZP.pos-* 2 a)))
    (trans (sym (ZP.pos-+ (2 ℕ.* a) x)) (trans (cong +_ (pair-count (λ _ → true) p q xs)) (ZP.pos-+ (count p xs) (count q xs))))
  quadruple : ∀ a x u v → + 2 * a + x ≡ u + v → + 4 * a ≡ + 2 * u + + 2 * v - + 2 * x
  quadruple a x u v e = trans (step a x) (cong (λ t → + 2 * t - + 2 * x) e ⟨trans⟩ expand u v x)
    where
    _⟨trans⟩_ = trans
    step : ∀ a x → + 4 * a ≡ + 2 * (+ 2 * a + x) - + 2 * x
    step = solve-∀
    expand : ∀ u v x → + 2 * (u + v) - + 2 * x ≡ + 2 * u + + 2 * v - + 2 * x
    expand = solve-∀
  cong₃ : ∀ {a a′ b b′ c c′ : ℤ} → a ≡ a′ → b ≡ b′ → c ≡ c′ → a + b - c ≡ a′ + b′ - c′
  cong₃ refl refl refl = refl
  tidy : ∀ N cp cq cx → (N - cp) + (N - cq) - (N - cx) ≡ N - cp - cq + cx
  tidy = solve-∀

private
  sum-pos : ∀ {n} (g : Fin n → ℕ) → + ΣN.sum g ≡ ΣZ.sum (λ i → + g i)
  sum-pos {zero} g = refl
  sum-pos {suc n} g = trans (ZP.pos-+ (g Data.Fin.Base.zero) _) (cong (λ u → + g Data.Fin.Base.zero + u) (sum-pos (λ i → g (Data.Fin.Base.suc i))))
    where import Data.Fin.Base

  -- Σ_x |f x| = Σ_i #{f_i}, Σ_x |f x|² = Σ_i Σ_j #{f_i ∧ f_j}.
  by-coordinates : ∀ {A : Set} {n} (f : A → Vector n) xs → total (λ x → weight (f x)) xs ≡ ΣN.sum (λ i → count (λ x → f x i) xs)
  by-coordinates f xs = trans (total-cong (λ x → weight-sum (f x)) xs)
    (trans (total-sum (λ x i → if f x i then 1 else 0) xs) (ΣN.sum-cong-≗ (λ i → sym (count-total (λ x → f x i) xs))))

  by-pairs : ∀ {A : Set} {n} (f : A → Vector n) xs →
    total (λ x → weight (f x) ℕ.* weight (f x)) xs ≡ ΣN.sum (λ i → ΣN.sum (λ j → count (λ x → f x i ∧ f x j) xs))
  by-pairs {n = n} f xs = trans (total-cong (λ x → weight-square (f x)) xs)
    (trans (total-sum (λ x i → ΣN.sum {n} (λ j → if f x i ∧ f x j then 1 else 0)) xs)
      (ΣN.sum-cong-≗ (λ i → trans (total-sum (λ x j → if f x i ∧ f x j then 1 else 0) xs)
        (ΣN.sum-cong-≗ (λ j → sym (count-total (λ x → f x i ∧ f x j) xs))))))

-- 2·Σ_x |f x| = Σ_i (#xs − χ(f_i)).
first-character : ∀ {A : Set} {n} (f : A → Vector n) xs →
  + 2 * + total (λ x → weight (f x)) xs ≡ ΣZ.sum {n} (λ i → + length xs - χ (λ x → f x i) xs)
first-character {n = n} f xs = trans (cong (λ u → + 2 * u) (trans (cong +_ (by-coordinates f xs)) (sum-pos (λ i → count (λ x → f x i) xs))))
  (trans (ΣZ.*-distribˡ-sum (+ 2) (λ i → + count (λ x → f x i) xs)) (ΣZ.sum-cong-≗ {n} (λ i → twice-count (λ x → f x i) xs)))

-- 4·Σ_x |f x|² = Σ_i Σ_j (#xs − χ(f_i) − χ(f_j) + χ(f_i ⊕ f_j)).
second-character : ∀ {A : Set} {n} (f : A → Vector n) xs →
  + 4 * + total (λ x → weight (f x) ℕ.* weight (f x)) xs
    ≡ ΣZ.sum {n} (λ i → ΣZ.sum {n} (λ j → + length xs - χ (λ x → f x i) xs - χ (λ x → f x j) xs + χ (λ x → f x i xor f x j) xs))
second-character {n = n} f xs =
  trans (cong (λ u → + 4 * u) (trans (cong +_ (by-pairs f xs))
          (trans (sum-pos {n} (λ i → ΣN.sum {n} (λ j → count (λ x → f x i ∧ f x j) xs))) (ΣZ.sum-cong-≗ {n} (λ i → sum-pos (λ j → count (λ x → f x i ∧ f x j) xs))))))
    (trans (ΣZ.*-distribˡ-sum (+ 4) (λ i → ΣZ.sum {n} (λ j → + count (λ x → f x i ∧ f x j) xs)))
      (ΣZ.sum-cong-≗ {n} (λ i → trans (ΣZ.*-distribˡ-sum (+ 4) (λ j → + count (λ x → f x i ∧ f x j) xs))
        (ΣZ.sum-cong-≗ {n} (λ j → pair-character (λ x → f x i) (λ x → f x j) xs)))))

------------------------------------------------------------------------
-- Filtered and product sample lists.

open import Data.List.Base using (filterᵇ)

-- Σ_{x ∈ xs} g(x) in ℤ.
totalℤ : ∀ {A : Set} → (A → ℤ) → List A → ℤ
totalℤ g [] = + 0
totalℤ g (x ∷ xs) = g x + totalℤ g xs

count-filterᵇ : ∀ {A : Set} (q p : A → Bool) xs → count p (filterᵇ q xs) ≡ count (λ x → q x ∧ p x) xs
count-filterᵇ q p [] = refl
count-filterᵇ q p (x ∷ xs) with q x
... | true = cong (λ c → (if p x then 1 else 0) ℕ.+ c) (count-filterᵇ q p xs)
... | false = count-filterᵇ q p xs

length-filterᵇ : ∀ {A : Set} (q : A → Bool) xs → length (filterᵇ q xs) ≡ count q xs
length-filterᵇ q [] = refl
length-filterᵇ q (x ∷ xs) with q x
... | true = cong suc (length-filterᵇ q xs)
... | false = length-filterᵇ q xs

-- Σ over a filtered list is the gated sum.
totalℤ-filterᵇ : ∀ {A : Set} (q : A → Bool) (g : A → ℤ) xs → totalℤ g (filterᵇ q xs) ≡ totalℤ (λ x → if q x then g x else + 0) xs
totalℤ-filterᵇ q g [] = refl
totalℤ-filterᵇ q g (x ∷ xs) with q x
... | true = cong (λ u → g x + u) (totalℤ-filterᵇ q g xs)
... | false = trans (totalℤ-filterᵇ q g xs) (sym (ZP.+-identityˡ _))

-- χ on a product is the sum over the first factor of the inner characters.
χ-cartesian : ∀ {A B : Set} (P : A → B → Bool) xs ys →
  χ (λ st → P (proj₁ st) (proj₂ st)) (cartesianProduct xs ys) ≡ totalℤ (λ x → χ (P x) ys) xs
χ-cartesian P [] ys = refl
χ-cartesian P (x ∷ xs) ys = trans (χ-++ _ (map (x ,_) ys) (cartesianProduct xs ys))
  (cong₂ _+_ (χ-map _ (x ,_) ys) (χ-cartesian P xs ys))

-- Σ_x [q x]·(c − 2·g x) = #{q}·c − 2·Σ_x [q x]·g x.
totalℤ-affine : ∀ {A : Set} (q : A → Bool) (c : ℤ) (g : A → ℕ) xs →
  totalℤ (λ x → if q x then c - + 2 * + g x else + 0) xs ≡ + count q xs * c - + 2 * + total (λ x → if q x then g x else 0) xs
totalℤ-affine q c g [] = sym (trans (cong (λ u → u - + 2 * + 0) (ZP.*-zeroˡ c)) refl)
totalℤ-affine q c g (x ∷ xs) with q x
... | true = trans (cong (λ u → (c - + 2 * + g x) + u) (totalℤ-affine q c g xs))
  (trans (step c (+ g x) (+ count q xs) (+ total (λ y → if q y then g y else 0) xs))
    (sym (cong₂ (λ u v → u * c - + 2 * v) (ZP.pos-+ 1 (count q xs)) (ZP.pos-+ (g x) _))))
  where
  step : ∀ c g k t → (c - + 2 * g) + (k * c - + 2 * t) ≡ (+ 1 + k) * c - + 2 * (g + t)
  step = solve-∀
... | false = trans (ZP.+-identityˡ _) (totalℤ-affine q c g xs)
