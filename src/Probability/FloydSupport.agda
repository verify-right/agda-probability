{-# OPTIONS --safe --without-K #-}
-- The array form of Floyd's algorithm used by HQC's reference
-- implementation (vect_generate_random_support2, src/ref/vector.c, v5.1.0):
--
--   support[i] = i + c_i                                   (i < k)
--   for i = k − 2 down to 0:
--     if support[i] ∈ {support[i+1], …, support[k−1]} then support[i] = i
--
-- `support i` is this computation on positions offset by i, with the
-- backward loop as a right fold (`deduplicate`). `support-floyd`: position p
-- occurs in the result iff bit p of `floyd` is set, so the array form
-- samples exactly as the bit-vector specification of Probability.Floyd;
-- `support-distinct`, `support-range`: its entries are distinct and in range.
module Probability.FloydSupport where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false; _∨_; if_then_else_)
import Data.Bool.Properties as BP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.Floyd using (Choices; floyd; step; set)

member : ℕ → List ℕ → Bool
member x [] = false
member x (y ∷ ys) = (x ≡ᵇ y) ∨ member x ys

-- support[i] = i + c_i, from position i on.
values : ℕ → ∀ k r → Choices k r → List ℕ
values i zero r _ = []
values i (suc k) r (c , cs) = (i + toℕ c) ∷ values (suc i) k r cs

-- The backward loop: each entry is replaced by its index if it occurs later.
deduplicate : ℕ → List ℕ → List ℕ
deduplicate i [] = []
deduplicate i (s ∷ ss) = (if member s rest then i else s) ∷ rest
  where rest = deduplicate (suc i) ss

support : ℕ → ∀ k r → Choices k r → List ℕ
support i k r cs = deduplicate i (values i k r cs)

private
  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  ≢ᵇ : ∀ {x y} → x < y → (x ≡ᵇ y) ≡ false
  ≢ᵇ {zero} {suc y} _ = refl
  ≢ᵇ {suc x} {suc y} (s≤s x<y) = ≢ᵇ x<y

  ≡ᵇ-sym : ∀ x y → (x ≡ᵇ y) ≡ (y ≡ᵇ x)
  ≡ᵇ-sym zero zero = refl
  ≡ᵇ-sym zero (suc y) = refl
  ≡ᵇ-sym (suc x) zero = refl
  ≡ᵇ-sym (suc x) (suc y) = ≡ᵇ-sym x y

  -- does (p ≟ j) is equality of the underlying numbers.
  fin-≡ᵇ : ∀ {n} (p j : Fin n) → does (p FP.≟ j) ≡ (toℕ p ≡ᵇ toℕ j)
  fin-≡ᵇ F.zero F.zero = refl
  fin-≡ᵇ F.zero (F.suc j) = refl
  fin-≡ᵇ (F.suc p) F.zero = refl
  fin-≡ᵇ (F.suc p) (F.suc j) with p FP.≟ j | fin-≡ᵇ p j
  ... | yes refl | e = e
  ... | no _ | e = e

  shift : ∀ i x → (i + x ≡ᵇ i) ≡ (x ≡ᵇ 0)
  shift zero x = refl
  shift (suc i) x = shift i x

  false≢true : false ≡ true → ∀ {A : Set} → A
  false≢true ()

  cancel : ∀ i x y → (i + x ≡ᵇ i + y) ≡ (x ≡ᵇ y)
  cancel zero x y = refl
  cancel (suc i) x y = cancel i x y

-- Entries below the offset never occur.
low : ∀ i k r cs x → x < i → member x (support i k r cs) ≡ false
low i zero r cs x x<i = refl
low i (suc k) r (c , cs) x x<i with member (i + toℕ c) (support (suc i) k r cs)
... | true = cong₂ _∨_ (≢ᵇ x<i) (low (suc i) k r cs x (NP.m<n⇒m<1+n x<i))
... | false = cong₂ _∨_ (≢ᵇ (NP.<-≤-trans x<i (NP.m≤m+n i (toℕ c)))) (low (suc i) k r cs x (NP.m<n⇒m<1+n x<i))

support-floyd : ∀ i k r cs (p : Fin (k + r)) → member (i + toℕ p) (support i k r cs) ≡ floyd k r cs p
support-floyd i zero r cs p = refl
support-floyd i (suc k) r (c , cs) p = go c p
  where
  T = floyd k r cs
  rest = support (suc i) k r cs

  -- Position i + 1 + q of the tail is bit q of T.
  tail-bit : ∀ q → member (i + suc (toℕ q)) rest ≡ T q
  tail-bit q = trans (cong (λ y → member y rest) (NP.+-suc i (toℕ q))) (support-floyd (suc i) k r cs q)

  absent : member (i + 0) rest ≡ false
  absent = low (suc i) k r cs (i + 0) (subst (_< suc i) (sym (NP.+-identityʳ i)) (NP.n<1+n i))

  go : ∀ c p → member (i + toℕ p) ((if member (i + toℕ c) rest then i else i + toℕ c) ∷ rest) ≡ step T c p
  -- c = 0: the entry is i itself.
  go F.zero F.zero rewrite absent = trans (cong (_∨ false) (≡ᵇ-refl (i + 0))) refl
  go F.zero (F.suc q) rewrite absent =
    trans (cong (_∨ member (i + suc (toℕ q)) rest) (trans (≡ᵇ-sym (i + suc (toℕ q)) (i + 0)) (cancel i 0 (suc (toℕ q)))))
      (tail-bit q)
  -- c = j + 1: the entry is i + 1 + j unless that occurs later.
  go (F.suc j) p with T j in tj | member (i + suc (toℕ j)) rest in mj
  ... | true | false = false≢true (trans (sym mj) (trans (tail-bit j) tj))
  ... | false | true = false≢true (trans (sym tj) (trans (sym (tail-bit j)) mj))
  go (F.suc j) F.zero | true | true = trans (cong (_∨ member (i + 0) rest) (trans (cong (_≡ᵇ i) (NP.+-identityʳ i)) (≡ᵇ-refl i))) refl
  go (F.suc j) (F.suc q) | true | true =
    trans (cong (_∨ member (i + suc (toℕ q)) rest) (shift i (suc (toℕ q)))) (tail-bit q)
  go (F.suc j) F.zero | false | false rewrite absent =
    trans (cong (_∨ false) (cancel i 0 (suc (toℕ j)))) refl
  go (F.suc j) (F.suc q) | false | false =
    trans (cong₂ _∨_ (cancel i (suc (toℕ q)) (suc (toℕ j))) (tail-bit q))
      (trans (BP.∨-comm (toℕ q ≡ᵇ toℕ j) (T q)) (cong (T q ∨_) (sym (fin-≡ᵇ q j))))

-- The array is a set: its entries are distinct (`support-distinct`) and lie
-- in [i, i + k + r) (`support-range`). An entry replaced by its index i is
-- new because every later entry is at least i + 1 (`low`).
Distinct : List ℕ → Set
Distinct [] = ⊤
Distinct (s ∷ ss) = member s ss ≡ false × Distinct ss

support-distinct : ∀ i k r cs → Distinct (support i k r cs)
support-distinct i zero r cs = tt
support-distinct i (suc k) r (c , cs) with member (i + toℕ c) (support (suc i) k r cs) in e
... | true = low (suc i) k r cs i (NP.n<1+n i) , support-distinct (suc i) k r cs
... | false = e , support-distinct (suc i) k r cs

private
  -- Entries of the tail lie in [i + 1, i + 1 + m) ⊆ [i, i + (1 + m)).
  lift : ∀ i m {ss} → All (λ v → suc i ≤ v × v < suc i + m) ss → All (λ v → i ≤ v × v < i + suc m) ss
  lift i m = All.map (λ (le , lt) → NP.≤-trans (NP.n≤1+n i) le , NP.<-≤-trans lt (NP.≤-reflexive (sym (NP.+-suc i m))))

support-range : ∀ i k r cs → All (λ v → i ≤ v × v < i + (k + r)) (support i k r cs)
support-range i zero r cs = []
support-range i (suc k) r (c , cs) with member (i + toℕ c) (support (suc i) k r cs)
... | true = (NP.≤-refl , NP.m<m+n i (s≤s z≤n)) ∷ lift i (k + r) (support-range (suc i) k r cs)
... | false = (NP.m≤m+n i (toℕ c) , NP.+-monoʳ-< i (FP.toℕ<n c)) ∷ lift i (k + r) (support-range (suc i) k r cs)
