{-# OPTIONS --safe --without-K #-}
-- The multivariate hypergeometric count.
--
-- Colour the n coordinates with m colours (col : Fin n → Fin m), and let
-- size(c) be the number of coordinates of colour c. For κ : Fin m → ℕ, the
-- number of binary vectors v with exactly κ(c) ones of colour c, for
-- every c, is
--
--   Π_c C(size(c), κ(c))                                        (`colours`).
--
-- With one colour class A and its complement this is
-- `Probability.FixedWeight.hypergeometric`. Two masks A, B give four
-- colours (A ∧ B, A ∧ ¬B, ¬A ∧ B, ¬A ∧ ¬B), so the joint law of
-- (|v ∧ A|, |v ∧ B|) for uniform v of fixed weight depends only on the
-- four region sizes. Reference: N. L. Johnson, S. Kotz, N. Balakrishnan,
-- *Discrete Multivariate Distributions*, Wiley (1997), Ch. 39
-- (multivariate hypergeometric distributions).
--
-- Proof: induction on n, splitting on the first coordinate. If v₀ = 1 the
-- count of colour c₀ = col(0) drops by one; Pascal's rule at c₀ alone
-- (`prod-pascal`) matches the two halves.
module Probability.Colours where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (map)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; cons; tail; vectors; count; count-++; count-map; count-cong; count-none; choose)

-- Decidable equality of colours, as a Boolean.
same : ∀ {m} → Fin m → Fin m → Bool
same zero zero = true
same zero (suc j) = false
same (suc i) zero = false
same (suc i) (suc j) = same i j

same-refl : ∀ {m} (i : Fin m) → same i i ≡ true
same-refl zero = refl
same-refl (suc i) = same-refl i

same-sound : ∀ {m} (i j : Fin m) → same i j ≡ true → i ≡ j
same-sound zero zero _ = refl
same-sound (suc i) (suc j) e = cong suc (same-sound i j e)

same-false : ∀ {m} (i j : Fin m) → i ≢ j → same i j ≡ false
same-false zero zero ne = ⊥-elim (ne refl)
same-false zero (suc j) _ = refl
same-false (suc i) zero _ = refl
same-false (suc i) (suc j) ne = same-false i j (λ e → ne (cong suc e))

-- Π_{c < m} f(c) and "for all c".
prod : ∀ {m} → (Fin m → ℕ) → ℕ
prod {zero} f = 1
prod {suc m} f = f zero * prod (λ c → f (suc c))

every : ∀ {m} → (Fin m → Bool) → Bool
every {zero} p = true
every {suc m} p = p zero ∧ every (λ c → p (suc c))

prod-cong : ∀ {m} {f g : Fin m → ℕ} → (∀ c → f c ≡ g c) → prod f ≡ prod g
prod-cong {zero} e = refl
prod-cong {suc m} e = cong₂ _*_ (e zero) (prod-cong (λ c → e (suc c)))

every-cong : ∀ {m} {p q : Fin m → Bool} → (∀ c → p c ≡ q c) → every p ≡ every q
every-cong {zero} e = refl
every-cong {suc m} e = cong₂ _∧_ (e zero) (every-cong (λ c → e (suc c)))

every-false : ∀ {m} (p : Fin m → Bool) c → p c ≡ false → every p ≡ false
every-false p zero e rewrite e = refl
every-false p (suc c) e with p zero
... | true = every-false (λ c → p (suc c)) c e
... | false = refl

-- Pascal's rule at one index: if f = g = h away from c₀ and
-- f(c₀) = g(c₀) + h(c₀), then Π f = Π g + Π h.
prod-pascal : ∀ {m} (c₀ : Fin m) (f g h : Fin m → ℕ) →
  (∀ c → c ≢ c₀ → f c ≡ g c) → (∀ c → c ≢ c₀ → f c ≡ h c) → f c₀ ≡ g c₀ + h c₀ → prod f ≡ prod g + prod h
prod-pascal zero f g h eg eh e0 =
  trans (cong₂ _*_ e0 (prod-cong (λ c → eg (suc c) (λ ())))) (trans (NP.*-distribʳ-+ _ (g zero) (h zero))
    (cong (g zero * prod (λ c → g (suc c)) +_) (cong (h zero *_) (trans (sym (prod-cong (λ c → eg (suc c) (λ ())))) (prod-cong (λ c → eh (suc c) (λ ())))))))
prod-pascal (suc c₀) f g h eg eh e0 =
  trans (cong₂ _*_ (eg zero (λ ())) (prod-pascal c₀ (λ c → f (suc c)) (λ c → g (suc c)) (λ c → h (suc c))
          (λ c ne → eg (suc c) (λ e → ne (suc-injective e))) (λ c ne → eh (suc c) (λ e → ne (suc-injective e))) e0))
    (trans (NP.*-distribˡ-+ (g zero) _ _) (cong (g zero * prod (λ c → g (suc c)) +_) (cong (_* prod (λ c → h (suc c))) (trans (sym (eg zero (λ ()))) (eh zero (λ ()))))))
  where
  suc-injective : ∀ {m} {i j : Fin m} → Fin.suc i ≡ suc j → i ≡ j
  suc-injective refl = refl

------------------------------------------------------------------------
-- Colour classes.

module _ {m : ℕ} where

  -- Number of ones of v with colour c.
  part : ∀ {n} → (Fin n → Fin m) → Vector n → Fin m → ℕ
  part {zero} col v c = 0
  part {suc n} col v c = (if v zero ∧ same (col zero) c then 1 else 0) + part (λ i → col (suc i)) (tail v) c

  -- Number of coordinates of colour c.
  size : ∀ {n} → (Fin n → Fin m) → Fin m → ℕ
  size col = part col (λ _ → true)

  -- v has exactly κ(c) ones of colour c, for every c.
  Match : ∀ {n} → (Fin n → Fin m) → (Fin m → ℕ) → Vector n → Bool
  Match col κ v = every (λ c → part col v c ≡ᵇ κ c)

  private
    -- κ with one fewer at c₀.
    lower : Fin m → (Fin m → ℕ) → Fin m → ℕ
    lower c₀ κ c = if same c₀ c then Data.Nat.Base.pred (κ c) else κ c
      where import Data.Nat.Base

    base : (col : Fin zero → Fin m) (κ : Fin m → ℕ) → count (Match col κ) (vectors zero) ≡ prod (λ c → choose 0 (κ c))
    base col κ = trans (NP.+-identityʳ _) (go κ)
      where
      go : ∀ {k} (κ : Fin k → ℕ) → (if every (λ c → 0 ≡ᵇ κ c) then 1 else 0) ≡ prod (λ c → choose 0 (κ c))
      go {zero} κ = refl
      go {suc k} κ with κ zero
      ... | zero = trans (go (λ c → κ (suc c))) (sym (NP.+-identityʳ _))
      ... | suc _ = refl

    -- With v₀ = 1 and κ(c₀) = 0 nothing matches.
    true-zero : ∀ {n} (col : Fin (suc n) → Fin m) κ → κ (col zero) ≡ 0 →
      ∀ v → Match col κ (cons true v) ≡ false
    true-zero col κ e v = every-false _ (col zero)
      (trans (cong (λ b → (if b then 1 else 0) + part (λ i → col (suc i)) v (col zero) ≡ᵇ κ (col zero)) (same-refl (col zero)))
        (cong (suc (part (λ i → col (suc i)) v (col zero)) ≡ᵇ_) e))

    -- With v₀ = 1 and κ(c₀) = q + 1: match κ − e_{c₀} on the tail.
    true-step : ∀ {n} (col : Fin (suc n) → Fin m) κ q → κ (col zero) ≡ suc q →
      ∀ v → Match col κ (cons true v) ≡ Match (λ i → col (suc i)) (lower (col zero) κ) v
    true-step col κ q e v = every-cong point
      where
      point : ∀ c → ((if same (col zero) c then 1 else 0) + part (λ i → col (suc i)) v c ≡ᵇ κ c)
                  ≡ (part (λ i → col (suc i)) v c ≡ᵇ lower (col zero) κ c)
      point c with same (col zero) c in s
      ... | false = refl
      ... | true rewrite sym (same-sound (col zero) c s) | e = refl

    size-step : ∀ {n} (col : Fin (suc n) → Fin m) c → size col c ≡ (if same (col zero) c then 1 else 0) + size (λ i → col (suc i)) c
    size-step col c = refl

  -- The multivariate hypergeometric count.
  colours : ∀ {n} (col : Fin n → Fin m) (κ : Fin m → ℕ) →
    count (Match col κ) (vectors n) ≡ prod (λ c → choose (size col c) (κ c))
  colours {zero} col κ = base col κ
  colours {suc n} col κ =
    trans (count-++ (Match col κ) (map (cons false) (vectors n)) (map (cons true) (vectors n)))
      (trans (cong₂ _+_ (trans (count-map (Match col κ) (cons false) (vectors n)) (colours (λ i → col (suc i)) κ))
                        (count-map (Match col κ) (cons true) (vectors n)))
        (split (κ (col zero)) refl))
    where
    col′ : Fin n → Fin m
    col′ i = col (suc i)
    c₀ = col zero
    split : ∀ k → κ c₀ ≡ k →
      prod (λ c → choose (size col′ c) (κ c)) + count (λ v → Match col κ (cons true v)) (vectors n)
        ≡ prod (λ c → choose (size col c) (κ c))
    split zero e = trans (cong (prod (λ c → choose (size col′ c) (κ c)) +_) (count-none _ (true-zero col κ e) (vectors n)))
      (trans (NP.+-identityʳ _) (prod-cong point))
      where
      point : ∀ c → choose (size col′ c) (κ c) ≡ choose (size col c) (κ c)
      point c with same c₀ c in s
      ... | false = refl
      ... | true rewrite sym (same-sound c₀ c s) | e = refl
    split (suc q) e = trans (cong (prod (λ c → choose (size col′ c) (κ c)) +_)
        (trans (count-cong (true-step col κ q e) (vectors n)) (colours col′ (lower c₀ κ))))
      (sym (prod-pascal c₀ (λ c → choose (size col c) (κ c)) (λ c → choose (size col′ c) (κ c)) (λ c → choose (size col′ c) (lower c₀ κ c))
        (λ c ne → cong (λ b → choose ((if b then 1 else 0) + size col′ c) (κ c)) (same-false c₀ c (λ x → ne (sym x))))
        (λ c ne → trans (cong (λ b → choose ((if b then 1 else 0) + size col′ c) (κ c)) (same-false c₀ c (λ x → ne (sym x))))
                        (cong (λ b → choose (size col′ c) (if b then Data.Nat.Base.pred (κ c) else κ c)) (sym (same-false c₀ c (λ x → ne (sym x))))))
        (at-c₀)))
      where
      import Data.Nat.Base
      at-c₀ : choose (size col c₀) (κ c₀) ≡ choose (size col′ c₀) (κ c₀) + choose (size col′ c₀) (lower c₀ κ c₀)
      at-c₀ rewrite same-refl c₀ | e = NP.+-comm (choose (size col′ c₀) q) (choose (size col′ c₀) (suc q))
