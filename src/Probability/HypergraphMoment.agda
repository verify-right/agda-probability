{-# OPTIONS --safe --without-K #-}
-- First moments of hypergraph counts on the slice, and the expected
-- mixed additive energy of independent uniform supports.
--
-- `first-moment`: for a list H of s-sets and the weight-w vectors v,
--   Σ_v #{e ∈ H : e ⊆ v} = |H|·C(n − s, w − s),
-- i.e. E[#{e ⊆ X}] = |H|·(w)_s/(n)_s. It is linearity plus `inside`;
-- no independence is used.
--
-- `mixed-energy`: let shifts h range over n − 1 nonzero group elements and
-- `pair h` list the n pairs {x, x + h}. Then, for |A| = a, |B| = b,
--   E(A, B) = ab + Σ_{h ≠ 0} C_A(h)·C_B(h)
-- (`Fourier.MixedEnergy.energy-corr`, with C_A(0) = a), and for A, B
-- independent and uniform,
--   (n − 1)·E[E(A, B)] = (n − 1)ab + a(a − 1)b(b − 1),
-- i.e. E[E(A, B)] = ab + a(a − 1)b(b − 1)/(n − 1). Each C_A(h) has mean
-- n·C(n−2, a−2)/C(n, a) = a(a−1)/(n−1); independence of A and B makes the
-- mean of the product the product of the means. The theorem is stated
-- for an abstract pair structure, so it covers every finite abelian group
-- of order n (and any family of n − 1 perfect pair lists).
module Probability.HypergraphMoment where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; vectors; count; Event; choose; total; total-cong; count-total; fixed-weight-count)
open import Probability.ListTotals using (total-scale)
open import Probability.Finite using (total-swap; total-scaleʳ)
open import Probability.SliceMoments using (ff; inside; falling)

-- Number of edges of H inside v, counted only when |v| = w.
contained : ∀ {n} → ℕ → ℕ → List (Vector n) → Vector n → ℕ
contained w s H v = count (λ e → Event e w s v) H

first-moment : ∀ {n} w s (H : List (Vector n)) → All (λ e → weight e ≡ s) H → s ≤ w →
  total (contained w s H) (vectors n) ≡ length H * choose (n ∸ s) (w ∸ s)
first-moment {n} w s H ws le = begin
  total (λ v → count (λ e → Event e w s v) H) (vectors n)
    ≡⟨ total-cong (λ v → count-total (λ e → Event e w s v) H) (vectors n) ⟩
  total (λ v → total (λ e → ind (Event e w s v)) H) (vectors n)
    ≡⟨ total-swap (λ v e → ind (Event e w s v)) (vectors n) H ⟩
  total (λ e → total (λ v → ind (Event e w s v)) (vectors n)) H
    ≡⟨ each H ws ⟩
  length H * choose (n ∸ s) (w ∸ s) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  ind = λ b → if b then 1 else 0
  each : ∀ H → All (λ e → weight e ≡ s) H →
    total (λ e → total (λ v → ind (Event e w s v)) (vectors n)) H ≡ length H * choose (n ∸ s) (w ∸ s)
  each [] [] = refl
  each (e ∷ H) (refl ∷ ws) = cong₂ _+_
    (trans (sym (count-total (Event e w (weight e)) (vectors n))) (inside e w le)) (each H ws)

-- (m)₂ = m(m − 1).
ff-2 : ∀ m → ff m 2 ≡ m * (m ∸ 1)
ff-2 zero = refl
ff-2 (suc zero) = refl
ff-2 (suc (suc k)) = cong (suc (suc k) *_) (NP.*-identityʳ (suc k))

-- n(n − 1)·C(n − 2, a − 2) = a(a − 1)·C(n, a).
pairs-mean : ∀ n a → 2 ≤ a → n * (n ∸ 1) * choose (n ∸ 2) (a ∸ 2) ≡ choose n a * (a * (a ∸ 1))
pairs-mean n a le = trans (NP.*-comm (n * (n ∸ 1)) _)
  (trans (cong (choose (n ∸ 2) (a ∸ 2) *_) (sym (ff-2 n)))
    (trans (falling n a 2 le) (cong (choose n a *_) (ff-2 a))))

-- Σ_x Σ_y f x · g y = (Σ f)(Σ g).
total-product : ∀ {A B : Set} (f : A → ℕ) (g : B → ℕ) xs ys →
  total (λ x → total (λ y → f x * g y) ys) xs ≡ total f xs * total g ys
total-product f g xs ys = trans (total-cong (λ x → total-scale (f x) g ys) xs) (total-scaleʳ (total g ys) f xs)

module _ {S : Set} {n : ℕ} (hs : List S) (pair : S → List (Vector n))
  (pair-weight : ∀ h → All (λ e → weight e ≡ 2) (pair h))
  (pair-length : ∀ h → length (pair h) ≡ n)
  (shifts : length hs ≡ n ∸ 1) where

  -- 1 when |v| = w.
  gate : ℕ → Vector n → ℕ
  gate w v = if weight v ≡ᵇ w then 1 else 0

  -- E(A, B) on the slice pair: ab + Σ_{h ≠ 0} C_A(h)·C_B(h).
  energy : ℕ → ℕ → Vector n → Vector n → ℕ
  energy a b A B = gate a A * gate b B * (a * b) + total (λ h → contained a 2 (pair h) A * contained b 2 (pair h) B) hs

  private
    slices : ∀ w → total (gate w) (vectors n) ≡ choose n w
    slices w = trans (sym (count-total (λ v → weight v ≡ᵇ w) (vectors n))) (fixed-weight-count n w)

    pair-mean : ∀ w → 2 ≤ w → ∀ h → total (contained w 2 (pair h)) (vectors n) ≡ n * choose (n ∸ 2) (w ∸ 2)
    pair-mean w le h = trans (first-moment w 2 (pair h) (pair-weight h) le) (cong (_* choose (n ∸ 2) (w ∸ 2)) (pair-length h))

    total-const : ∀ {T : Set} c (xs : List T) → total (λ _ → c) xs ≡ length xs * c
    total-const c [] = refl
    total-const c (x ∷ xs) = cong (c +_) (total-const c xs)

  -- Σ_{|A| = a, |B| = b} (n − 1)·E(A, B) = C(n, a)·C(n, b)·((n − 1)ab + a(a − 1)b(b − 1)).
  mixed-energy : ∀ a b → 2 ≤ a → 2 ≤ b →
    (n ∸ 1) * total (λ A → total (λ B → energy a b A B) (vectors n)) (vectors n)
      ≡ choose n a * choose n b * ((n ∸ 1) * (a * b) + a * (a ∸ 1) * (b * (b ∸ 1)))
  mixed-energy a b la lb = begin
    (n ∸ 1) * total (λ A → total (λ B → energy a b A B) (vectors n)) (vectors n)
      ≡⟨ cong ((n ∸ 1) *_) split ⟩
    (n ∸ 1) * (choose n a * choose n b * (a * b) + (n ∸ 1) * (n * Ca * (n * Cb)))
      ≡⟨ arith (n ∸ 1) n Ca Cb (choose n a * choose n b * (a * b)) ⟩
    (n ∸ 1) * (choose n a * choose n b * (a * b)) + (n * (n ∸ 1) * Ca) * (n * (n ∸ 1) * Cb)
      ≡⟨ cong₂ (λ u v → (n ∸ 1) * (choose n a * choose n b * (a * b)) + u * v) (pairs-mean n a la) (pairs-mean n b lb) ⟩
    (n ∸ 1) * (choose n a * choose n b * (a * b)) + choose n a * (a * (a ∸ 1)) * (choose n b * (b * (b ∸ 1)))
      ≡⟨ final (n ∸ 1) (choose n a) (choose n b) a b (a ∸ 1) (b ∸ 1) ⟩
    choose n a * choose n b * ((n ∸ 1) * (a * b) + a * (a ∸ 1) * (b * (b ∸ 1))) ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    import Relation.Binary.PropositionalEquality
    Ca = choose (n ∸ 2) (a ∸ 2)
    Cb = choose (n ∸ 2) (b ∸ 2)
    V = vectors n
    arith : ∀ m n x y z → m * (z + m * (n * x * (n * y))) ≡ m * z + n * m * x * (n * m * y)
    arith = solve-∀
    final : ∀ m p q a b a′ b′ → m * (p * q * (a * b)) + p * (a * a′) * (q * (b * b′)) ≡ p * q * (m * (a * b) + a * a′ * (b * b′))
    final = solve-∀
    cross : ∀ h → total (λ A → total (λ B → contained a 2 (pair h) A * contained b 2 (pair h) B) V) V
                  ≡ n * Ca * (n * Cb)
    cross h = trans (total-product (contained a 2 (pair h)) (contained b 2 (pair h)) V V)
      (cong₂ _*_ (pair-mean a la h) (pair-mean b lb h))
    split : total (λ A → total (λ B → energy a b A B) V) V ≡ choose n a * choose n b * (a * b) + (n ∸ 1) * (n * Ca * (n * Cb))
    split = begin
      total (λ A → total (λ B → energy a b A B) V) V
        ≡⟨ total-cong (λ A → Probability.FixedWeight.total-+ (λ B → gate a A * gate b B * (a * b)) _ V) V ⟩
      total (λ A → total (λ B → gate a A * gate b B * (a * b)) V + total (λ B → total (λ h → contained a 2 (pair h) A * contained b 2 (pair h) B) hs) V) V
        ≡⟨ Probability.FixedWeight.total-+ _ _ V ⟩
      total (λ A → total (λ B → gate a A * gate b B * (a * b)) V) V + total (λ A → total (λ B → total (λ h → contained a 2 (pair h) A * contained b 2 (pair h) B) hs) V) V
        ≡⟨ cong₂ _+_ diag off ⟩
      choose n a * choose n b * (a * b) + (n ∸ 1) * (n * Ca * (n * Cb)) ∎
      where
      import Probability.FixedWeight
      diag : total (λ A → total (λ B → gate a A * gate b B * (a * b)) V) V ≡ choose n a * choose n b * (a * b)
      diag = trans (total-cong (λ A → total-scaleʳ (a * b) (λ B → gate a A * gate b B) V) V)
        (trans (total-scaleʳ (a * b) (λ A → total (λ B → gate a A * gate b B) V) V)
          (cong (_* (a * b)) (trans (total-product (gate a) (gate b) V V) (cong₂ _*_ (slices a) (slices b)))))
      off : total (λ A → total (λ B → total (λ h → contained a 2 (pair h) A * contained b 2 (pair h) B) hs) V) V ≡ (n ∸ 1) * (n * Ca * (n * Cb))
      off = trans (total-cong (λ A → total-swap (λ B h → contained a 2 (pair h) A * contained b 2 (pair h) B) V hs) V)
        (trans (total-swap (λ A h → total (λ B → contained a 2 (pair h) A * contained b 2 (pair h) B) V) V hs)
          (trans (total-cong cross hs) (trans (total-const (n * Ca * (n * Cb)) hs) (cong (_* (n * Ca * (n * Cb))) shifts))))
