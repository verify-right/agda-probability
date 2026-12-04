{-# OPTIONS --safe --without-K #-}
-- The joint law of two overlaps |v ∧ A| and |v ∧ B| for fixed-weight v.
--
-- Two masks A, B cut the coordinates into four regions
--   R₀ = A ∧ B,  R₁ = A ∧ ¬B,  R₂ = ¬A ∧ B,  R₃ = ¬A ∧ ¬B
-- of sizes s₀, …, s₃. Writing i, j, k, l for the number of ones of v in
-- each region, |v| = i + j + k + l, |v ∧ A| = i + j and |v ∧ B| = i + k.
-- So for any property G of the two overlaps (`pair-law`)
--
--   #{v : |v| = w, G(|v ∧ A|, |v ∧ B|)}
--     = Σ_{i ≤ s₀} Σ_{j ≤ s₁} Σ_{k ≤ s₂} [G(i + j, i + k)]·[i + j + k ≤ w]
--         · C(s₀, i)·C(s₁, j)·C(s₂, k)·C(s₃, w − i − j − k),
--
-- by conditioning on the region counts (`condition`) and the multivariate
-- hypergeometric count `Probability.Colours.colours`.
module Probability.PairOverlap where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _≤ᵇ_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_; T)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; tail; weight; common; vectors; count; count-cong; count-none; choose; upto)
open import Probability.Colours using (same; part; size; Match; colours; prod)

[_] : Bool → ℕ
[ b ] = if b then 1 else 0

------------------------------------------------------------------------
-- Conditioning a count on the value of a bounded statistic.

private
  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  ≢⇒false : ∀ {m n} → m ≢ n → (m ≡ᵇ n) ≡ false
  ≢⇒false {m} {n} ne with m ≡ᵇ n in e
  ... | false = refl
  ... | true = ⊥-elim (ne (NP.≡ᵇ⇒≡ m n (subst T (sym e) _)))
    where open import Data.Unit.Base using (tt)

  upto-+ : ∀ (f g : ℕ → ℕ) N → upto (λ i → f i + g i) N ≡ upto f N + upto g N
  upto-+ f g zero = refl
  upto-+ f g (suc N) = trans (cong (_+ (f (suc N) + g (suc N))) (upto-+ f g N)) (swap (upto f N) (upto g N) (f (suc N)) (g (suc N)))
    where
    swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap = solve-∀

  upto-zero : ∀ (f : ℕ → ℕ) → (∀ i → f i ≡ 0) → ∀ N → upto f N ≡ 0
  upto-zero f z zero = z 0
  upto-zero f z (suc N) = cong₂ _+_ (upto-zero f z N) (z (suc N))

  -- Σ_{i ≤ N} [c = i ∧ φ(i)] = [φ(c)] for c ≤ N.
  select : ∀ (φ : ℕ → Bool) c N → c ≤ N → upto (λ i → [ (c ≡ᵇ i) ∧ φ i ]) N ≡ [ φ c ]
  select φ c zero z≤n = refl
  select φ c (suc N) c≤sN with c NP.≟ suc N
  ... | yes refl =
        trans (cong (_+ [ (suc N ≡ᵇ suc N) ∧ φ (suc N) ]) (zero-below _ off N NP.≤-refl))
          (cong (λ b → [ b ∧ φ (suc N) ]) (≡ᵇ-refl N))
    where
    off : ∀ i → i ≤ N → [ (suc N ≡ᵇ i) ∧ φ i ] ≡ 0
    off i i≤N = cong (λ b → [ b ∧ φ i ]) (≢⇒false (λ e → NP.<-irrefl (sym e) (s≤s i≤N)))
    zero-below : ∀ (f : ℕ → ℕ) → (∀ i → i ≤ N → f i ≡ 0) → ∀ M → M ≤ N → upto f M ≡ 0
    zero-below f z zero _ = z 0 z≤n
    zero-below f z (suc M) M≤N = cong₂ _+_ (zero-below f z M (NP.≤-trans (NP.n≤1+n M) M≤N)) (z (suc M) M≤N)
  ... | no ne =
        trans (cong₂ _+_ (select φ c N (NP.≤-pred (NP.≤∧≢⇒< c≤sN ne))) (cong (λ b → [ b ∧ φ (suc N) ]) (≢⇒false ne)))
          (NP.+-identityʳ _)

-- #{x : φ(s(x), x)} = Σ_{i ≤ N} #{x : s(x) = i, φ(i, x)}, when s ≤ N.
condition : ∀ {X : Set} (s : X → ℕ) N → (∀ x → s x ≤ N) → (φ : ℕ → X → Bool) (xs : List X) →
  count (λ x → φ (s x) x) xs ≡ upto (λ i → count (λ x → (s x ≡ᵇ i) ∧ φ i x) xs) N
condition s N bound φ [] = sym (upto-zero (λ _ → 0) (λ _ → refl) N)
condition s N bound φ (x ∷ xs) =
  trans (cong₂ _+_ (sym (select (λ i → φ i x) (s x) N (bound x))) (condition s N bound φ xs))
    (sym (upto-+ (λ i → [ (s x ≡ᵇ i) ∧ φ i x ]) (λ i → count (λ y → (s y ≡ᵇ i) ∧ φ i y) xs) N))

------------------------------------------------------------------------
-- Four regions.

code : Bool → Bool → Fin 4
code true true = zero
code true false = suc zero
code false true = suc (suc zero)
code false false = suc (suc (suc zero))

module Regions {n : ℕ} (A B : Vector n) where

  col : Fin n → Fin 4
  col t = code (A t) (B t)

  p₀ p₁ p₂ p₃ : Vector n → ℕ
  p₀ v = part col v zero
  p₁ v = part col v (suc zero)
  p₂ v = part col v (suc (suc zero))
  p₃ v = part col v (suc (suc (suc zero)))

  s₀ s₁ s₂ s₃ : ℕ
  s₀ = size col zero
  s₁ = size col (suc zero)
  s₂ = size col (suc (suc zero))
  s₃ = size col (suc (suc (suc zero)))

private
  shift : ∀ a b c d p q r s → (a + b + c + d) + (p + q + r + s) ≡ (a + p) + (b + q) + (c + r) + (d + s)
  shift = solve-∀
  shift₂ : ∀ a b p q → (a + b) + (p + q) ≡ (a + p) + (b + q)
  shift₂ = solve-∀

  h : Bool → Bool → Bool → Fin 4 → ℕ
  h a b x c = [ x ∧ same (code a b) c ]

  head-weight : ∀ a b x → [ x ] ≡ h a b x zero + h a b x (suc zero) + h a b x (suc (suc zero)) + h a b x (suc (suc (suc zero)))
  head-weight true true true = refl
  head-weight true true false = refl
  head-weight true false true = refl
  head-weight true false false = refl
  head-weight false true true = refl
  head-weight false true false = refl
  head-weight false false true = refl
  head-weight false false false = refl

  head-A : ∀ a b x → [ a ∧ x ] ≡ h a b x zero + h a b x (suc zero)
  head-A true true true = refl
  head-A true true false = refl
  head-A true false true = refl
  head-A true false false = refl
  head-A false true true = refl
  head-A false true false = refl
  head-A false false true = refl
  head-A false false false = refl

  head-B : ∀ a b x → [ b ∧ x ] ≡ h a b x zero + h a b x (suc (suc zero))
  head-B true true true = refl
  head-B true true false = refl
  head-B true false true = refl
  head-B true false false = refl
  head-B false true true = refl
  head-B false true false = refl
  head-B false false true = refl
  head-B false false false = refl

-- |v| = i + j + k + l, |v ∧ A| = i + j, |v ∧ B| = i + k.
weight-parts : ∀ {n} (A B v : Vector n) → let open Regions A B in weight v ≡ p₀ v + p₁ v + p₂ v + p₃ v
weight-parts {zero} A B v = refl
weight-parts {suc n} A B v = trans (cong₂ _+_ (head-weight (A zero) (B zero) (v zero)) (weight-parts (tail A) (tail B) (tail v))) (shift (h (A zero) (B zero) (v zero) zero) (h (A zero) (B zero) (v zero) (suc zero)) (h (A zero) (B zero) (v zero) (suc (suc zero))) (h (A zero) (B zero) (v zero) (suc (suc (suc zero)))) (part (λ i → code (A (suc i)) (B (suc i))) (tail v) zero) (part (λ i → code (A (suc i)) (B (suc i))) (tail v) (suc zero)) (part (λ i → code (A (suc i)) (B (suc i))) (tail v) (suc (suc zero))) (part (λ i → code (A (suc i)) (B (suc i))) (tail v) (suc (suc (suc zero)))))

common-A : ∀ {n} (A B v : Vector n) → let open Regions A B in common A v ≡ p₀ v + p₁ v
common-A {zero} A B v = refl
common-A {suc n} A B v = trans (cong₂ _+_ (head-A (A zero) (B zero) (v zero)) (common-A (tail A) (tail B) (tail v))) (shift₂ (h (A zero) (B zero) (v zero) zero) (h (A zero) (B zero) (v zero) (suc zero)) (part (λ i → code (A (suc i)) (B (suc i))) (tail v) zero) (part (λ i → code (A (suc i)) (B (suc i))) (tail v) (suc zero)))

common-B : ∀ {n} (A B v : Vector n) → let open Regions A B in common B v ≡ p₀ v + p₂ v
common-B {zero} A B v = refl
common-B {suc n} A B v = trans (cong₂ _+_ (head-B (A zero) (B zero) (v zero)) (common-B (tail A) (tail B) (tail v))) (shift₂ (h (A zero) (B zero) (v zero) zero) (h (A zero) (B zero) (v zero) (suc (suc zero))) (part (λ i → code (A (suc i)) (B (suc i))) (tail v) zero) (part (λ i → code (A (suc i)) (B (suc i))) (tail v) (suc (suc zero))))

-- Each region count is at most the region size.
part≤size : ∀ {n m} (col : Fin n → Fin m) v c → part col v c ≤ size col c
part≤size {zero} col v c = z≤n
part≤size {suc n} col v c with v zero | same (col zero) c
... | true | true = s≤s (part≤size (λ i → col (suc i)) (tail v) c)
... | true | false = part≤size (λ i → col (suc i)) (tail v) c
... | false | true = NP.m≤n⇒m≤1+n (part≤size (λ i → col (suc i)) (tail v) c)
... | false | false = part≤size (λ i → col (suc i)) (tail v) c

------------------------------------------------------------------------
-- The joint law.

module _ {n : ℕ} (A B : Vector n) (w : ℕ) (G : ℕ → ℕ → Bool) where
  open Regions A B

  -- The summand.
  term : ℕ → ℕ → ℕ → ℕ
  term i j k = if G (i + j) (i + k) ∧ (i + j + k ≤ᵇ w)
               then choose s₀ i * choose s₁ j * choose s₂ k * choose s₃ (w ∸ (i + j + k)) else 0

  pair-law : count (λ v → (weight v ≡ᵇ w) ∧ G (common A v) (common B v)) (vectors n)
           ≡ upto (λ i → upto (λ j → upto (λ k → term i j k) s₂) s₁) s₀
  pair-law = trans (count-cong rewrite₀ (vectors n))
    (trans (condition p₀ s₀ (λ v → part≤size col v zero) φ₀ (vectors n))
      (upto-cong (λ i → trans (condition p₁ s₁ (λ v → part≤size col v (suc zero)) (φ₁ i) (vectors n))
        (upto-cong (λ j → trans (condition p₂ s₂ (λ v → part≤size col v (suc (suc zero))) (φ₂ i j) (vectors n))
          (upto-cong (λ k → last i j k) s₂)) s₁)) s₀))
    where
    upto-cong : ∀ {f g : ℕ → ℕ} → (∀ i → f i ≡ g i) → ∀ N → upto f N ≡ upto g N
    upto-cong e zero = e 0
    upto-cong e (suc N) = cong₂ _+_ (upto-cong e N) (e (suc N))

    φ₀ : ℕ → Vector n → Bool
    φ₀ i v = (i + p₁ v + p₂ v + p₃ v ≡ᵇ w) ∧ G (i + p₁ v) (i + p₂ v)
    φ₁ : ℕ → ℕ → Vector n → Bool
    φ₁ i j v = (p₀ v ≡ᵇ i) ∧ ((i + j + p₂ v + p₃ v ≡ᵇ w) ∧ G (i + j) (i + p₂ v))
    φ₂ : ℕ → ℕ → ℕ → Vector n → Bool
    φ₂ i j k v = (p₁ v ≡ᵇ j) ∧ ((p₀ v ≡ᵇ i) ∧ ((i + j + k + p₃ v ≡ᵇ w) ∧ G (i + j) (i + k)))

    rewrite₀ : ∀ v → ((weight v ≡ᵇ w) ∧ G (common A v) (common B v)) ≡ φ₀ (p₀ v) v
    rewrite₀ v = cong₂ (λ a b → (a ≡ᵇ w) ∧ b) (weight-parts A B v) (cong₂ G (common-A A B v) (common-B A B v))

    -- a + p = w  ⇔  a ≤ w and p = w − a.
    sum-is : ∀ a p → (a + p ≡ᵇ w) ≡ (if a ≤ᵇ w then (p ≡ᵇ w ∸ a) else false)
    sum-is a p with a ≤ᵇ w in e
    ... | true = trans (cong (λ t → a + p ≡ᵇ t) (sym (NP.m+[n∸m]≡n (NP.≤ᵇ⇒≤ a w (subst T (sym e) _))))) (cancel a (w ∸ a))
      where
      open import Data.Unit.Base using (tt)
      cancel : ∀ a d → (a + p ≡ᵇ a + d) ≡ (p ≡ᵇ d)
      cancel zero d = refl
      cancel (suc a) d = cancel a d
    ... | false = ≢⇒false (λ eq → subst T e (NP.≤⇒≤ᵇ (subst (a ≤_) eq (NP.m≤m+n a p))))

    κ : ℕ → ℕ → ℕ → Fin 4 → ℕ
    κ i j k zero = i
    κ i j k (suc zero) = j
    κ i j k (suc (suc zero)) = k
    κ i j k (suc (suc (suc zero))) = w ∸ (i + j + k)

    point : ∀ i j k v → ((p₂ v ≡ᵇ k) ∧ φ₂ i j k v) ≡ ((G (i + j) (i + k) ∧ (i + j + k ≤ᵇ w)) ∧ Match col (κ i j k) v)
    point i j k v rewrite sum-is (i + j + k) (p₃ v)
      with p₀ v ≡ᵇ i | p₁ v ≡ᵇ j | p₂ v ≡ᵇ k | G (i + j) (i + k) | i + j + k ≤ᵇ w | p₃ v ≡ᵇ w ∸ (i + j + k)
    ... | a | b | false | g | l | d = sym (lemma₃ a b g l d)
      where
      lemma₃ : ∀ a b g l d → ((g ∧ l) ∧ (a ∧ (b ∧ (false ∧ (d ∧ true))))) ≡ false
      lemma₃ a b false l d = refl
      lemma₃ a b true false d = refl
      lemma₃ false b true true d = refl
      lemma₃ true false true true d = refl
      lemma₃ true true true true d = refl
    ... | a | false | true | g | l | d = sym (lemma₁ a g l d)
      where
      lemma₁ : ∀ a g l d → ((g ∧ l) ∧ (a ∧ (false ∧ (true ∧ (d ∧ true))))) ≡ false
      lemma₁ a false l d = refl
      lemma₁ a true false d = refl
      lemma₁ false true true d = refl
      lemma₁ true true true d = refl
    ... | false | true | true | g | l | d = sym (lemma₀ g l)
      where
      lemma₀ : ∀ g l → ((g ∧ l) ∧ false) ≡ false
      lemma₀ false l = refl
      lemma₀ true false = refl
      lemma₀ true true = refl
    ... | true | true | true | false | false | false = refl
    ... | true | true | true | false | false | true = refl
    ... | true | true | true | false | true | false = refl
    ... | true | true | true | false | true | true = refl
    ... | true | true | true | true | false | false = refl
    ... | true | true | true | true | false | true = refl
    ... | true | true | true | true | true | false = refl
    ... | true | true | true | true | true | true = refl

    last : ∀ i j k → count (λ v → (p₂ v ≡ᵇ k) ∧ φ₂ i j k v) (vectors n) ≡ term i j k
    last i j k = trans (count-cong (point i j k) (vectors n)) (gate (G (i + j) (i + k) ∧ (i + j + k ≤ᵇ w)))
      where
      gate : ∀ c → count (λ v → c ∧ Match col (κ i j k) v) (vectors n)
                 ≡ (if c then choose s₀ i * choose s₁ j * choose s₂ k * choose s₃ (w ∸ (i + j + k)) else 0)
      gate false = count-none _ (λ v → refl) (vectors n)
      gate true = trans (colours col (κ i j k)) (reassoc (choose s₀ i) (choose s₁ j) (choose s₂ k) (choose s₃ (w ∸ (i + j + k))))
        where
        reassoc : ∀ a b c d → a * (b * (c * (d * 1))) ≡ a * b * c * d
        reassoc = solve-∀

-- s₀ = |A ∧ B|; with `weight-parts` and `common-A`, `common-B` at the
-- all-ones vector this determines all four region sizes from |A|, |B|,
-- |A ∧ B| and n.
region₀ : ∀ {n} (A B : Vector n) → weight (λ t → A t ∧ B t) ≡ Regions.s₀ A B
region₀ {zero} A B = refl
region₀ {suc n} A B = cong₂ _+_ (head (A zero) (B zero)) (region₀ (tail A) (tail B))
  where
  head : ∀ a b → [ a ∧ b ] ≡ [ true ∧ same (code a b) zero ]
  head true true = refl
  head true false = refl
  head false true = refl
  head false false = refl
