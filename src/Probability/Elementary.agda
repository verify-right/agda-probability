{-# OPTIONS --safe --without-K #-}
-- Three descriptions of the elementary symmetric polynomials agree.
--
-- `FactorialMoments.elementary` computes eₖ(x₀, …, x_{J−1}) by the dynamic
-- program eₖ₊₁(x₀, x′) = eₖ₊₁(x′) + x₀·eₖ(x′), with O(J·k) operations.
--   * Subset enumeration (`subsets`): eₖ(x) = Σ_{S ⊆ {0..J−1}, |S| = k} Π_{j ∈ S} xⱼ,
--     the sum running over all 2^J masks (`masks`).
--   * Generating function (`generating`): Σ_{k ≤ J} eₖ(x)·zᵏ = Π_j (1 + xⱼ·z).
-- Both hold in every commutative semiring. With xⱼ = Pr[block j fails]
-- these are the joint-failure sums of `FactorialMoments.conjunction-sum`
-- for independent events. Reference: Macdonald, *Symmetric Functions and
-- Hall Polynomials*, 2nd ed. (1995), Ch. I §2, (2.2).
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.Elementary {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_)
import Data.Nat.Properties as ℕ
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Probability.FactorialMoments R using (elementary; count)
open import Relation.Binary.Reasoning.Setoid setoid

cons : ∀ {J} → Bool → (Fin J → Bool) → Fin (suc J) → Bool
cons b s zero = b
cons b s (suc j) = s j

-- Σ over all 2^J masks s : Fin J → Bool.
masks : ∀ {J} → ((Fin J → Bool) → Carrier) → Carrier
masks {zero} f = f (λ ())
masks {suc J} f = masks (λ s → f (cons false s)) + masks (λ s → f (cons true s))

masks-cong : ∀ {J} {f g : (Fin J → Bool) → Carrier} → (∀ s → f s ≈ g s) → masks f ≈ masks g
masks-cong {zero} h = h _
masks-cong {suc J} h = +-cong (masks-cong {J} (λ s → h (cons false s))) (masks-cong {J} (λ s → h (cons true s)))

masks-+ : ∀ {J} (f g : (Fin J → Bool) → Carrier) → masks (λ s → f s + g s) ≈ masks f + masks g
masks-+ {zero} f g = refl
masks-+ {suc J} f g = trans (+-cong (masks-+ (λ s → f (cons false s)) (λ s → g (cons false s))) (masks-+ (λ s → f (cons true s)) (λ s → g (cons true s)))) (+-assoc-swap _ _ _ _)
  where
  +-assoc-swap : ∀ a b c d → (a + b) + (c + d) ≈ (a + c) + (b + d)
  +-assoc-swap a b c d = begin
    (a + b) + (c + d) ≈⟨ +-assoc a b (c + d) ⟩
    a + (b + (c + d)) ≈⟨ +-cong refl (sym (+-assoc b c d)) ⟩
    a + ((b + c) + d) ≈⟨ +-cong refl (+-cong (+-comm b c) refl) ⟩
    a + ((c + b) + d) ≈⟨ +-cong refl (+-assoc c b d) ⟩
    a + (c + (b + d)) ≈⟨ sym (+-assoc a c (b + d)) ⟩
    (a + c) + (b + d) ∎

masks-scale : ∀ {J} a (f : (Fin J → Bool) → Carrier) → masks (λ s → a * f s) ≈ a * masks f
masks-scale {zero} a f = refl
masks-scale {suc J} a f = trans (+-cong (masks-scale a (λ s → f (cons false s))) (masks-scale a (λ s → f (cons true s)))) (sym (distribˡ a _ _))

masks-zero : ∀ {J} → masks {J} (λ _ → 0#) ≈ 0#
masks-zero {zero} = refl
masks-zero {suc J} = trans (+-cong (masks-zero {J}) (masks-zero {J})) (+-identityˡ 0#)

-- Π_{j : s j} xⱼ.
monomial : ∀ {J} → (Fin J → Carrier) → (Fin J → Bool) → Carrier
monomial {zero} x s = 1#
monomial {suc J} x s = (if s zero then x zero else 1#) * monomial (λ j → x (suc j)) (λ j → s (suc j))

-- [|S| = k] · Π_{j ∈ S} xⱼ.
term : ∀ {J} → ℕ → (Fin J → Carrier) → (Fin J → Bool) → Carrier
term k x s = if count s ≡ᵇ k then monomial x s else 0#

-- eₖ(x) = Σ_{|S| = k} Π_{j ∈ S} xⱼ.
subsets : ∀ {J} k (x : Fin J → Carrier) → masks (term k x) ≈ elementary k x
subsets {zero} zero x = refl
subsets {zero} (suc k) x = refl
subsets {suc J} k x = begin
  masks (term k x ∘₀ false) + masks (term k x ∘₀ true)
    ≈⟨ +-cong (masks-cong (λ s → out s)) (masks-cong (λ s → inn s)) ⟩
  masks (term k x′) + masks (λ s → x zero * term′ k s)
    ≈⟨ +-cong (subsets k x′) (masks-scale (x zero) (term′ k)) ⟩
  elementary k x′ + x zero * masks (term′ k)
    ≈⟨ split k ⟩
  elementary k x ∎
  where
  x′ = λ j → x (suc j)
  _∘₀_ : ((Fin (suc J) → Bool) → Carrier) → Bool → (Fin J → Bool) → Carrier
  (f ∘₀ b) s = f (cons b s)
  -- the masks with the first entry true, of size k: masks of size k − 1 of the rest
  term′ : ℕ → (Fin J → Bool) → Carrier
  term′ zero s = 0#
  term′ (suc k) s = term k x′ s
  out : ∀ s → (term k x ∘₀ false) s ≈ term k x′ s
  out s with count s ≡ᵇ k
  ... | true = *-identityˡ _
  ... | false = refl
  inn′ : ∀ k₀ s → (term k₀ x ∘₀ true) s ≈ x zero * term′ k₀ s
  inn′ zero s = sym (zeroʳ (x zero))
  inn′ (suc k′) s with count s ≡ᵇ k′
  ... | true = refl
  ... | false = sym (zeroʳ (x zero))
  inn : ∀ s → (term k x ∘₀ true) s ≈ x zero * term′ k s
  inn = inn′ k
  split : ∀ k → elementary k x′ + x zero * masks (term′ k) ≈ elementary k x
  split zero = sym-zero
    where
    sym-zero : elementary zero x′ + x zero * masks (term′ zero) ≈ 1#
    sym-zero = trans (+-cong refl (trans (*-cong refl (masks-zero {J})) (zeroʳ (x zero)))) (+-identityʳ 1#)
  split (suc k) = +-cong refl (*-cong refl (subsets k x′))

------------------------------------------------------------------------
-- The generating function.

-- Σ_{k < K} cₖ·zᵏ.
series : ℕ → (ℕ → Carrier) → Carrier → Carrier
series zero c z = 0#
series (suc K) c z = c zero + z * series K (λ k → c (suc k)) z

-- Π_j (1 + xⱼ·z).
product : ∀ {J} → (Fin J → Carrier) → Carrier → Carrier
product {zero} x z = 1#
product {suc J} x z = (1# + x zero * z) * product (λ j → x (suc j)) z

series-cong : ∀ K {c d : ℕ → Carrier} → (∀ k → c k ≈ d k) → ∀ z → series K c z ≈ series K d z
series-cong zero h z = refl
series-cong (suc K) h z = +-cong (h zero) (*-cong refl (series-cong K (λ k → h (suc k)) z))

series-+ : ∀ K (c d : ℕ → Carrier) z → series K (λ k → c k + d k) z ≈ series K c z + series K d z
series-+ zero c d z = sym (+-identityˡ 0#)
series-+ (suc K) c d z = begin
  (c zero + d zero) + z * series K (λ k → c (suc k) + d (suc k)) z
    ≈⟨ +-cong refl (trans (*-cong refl (series-+ K _ _ z)) (distribˡ z _ _)) ⟩
  (c zero + d zero) + (z * series K c′ z + z * series K d′ z)
    ≈⟨ swap (c zero) (d zero) _ _ ⟩
  (c zero + z * series K c′ z) + (d zero + z * series K d′ z) ∎
  where
  c′ = λ k → c (suc k)
  d′ = λ k → d (suc k)
  swap : ∀ a b p q → (a + b) + (p + q) ≈ (a + p) + (b + q)
  swap a b p q = begin
    (a + b) + (p + q) ≈⟨ +-assoc a b (p + q) ⟩
    a + (b + (p + q)) ≈⟨ +-cong refl (sym (+-assoc b p q)) ⟩
    a + ((b + p) + q) ≈⟨ +-cong refl (+-cong (+-comm b p) refl) ⟩
    a + ((p + b) + q) ≈⟨ +-cong refl (+-assoc p b q) ⟩
    a + (p + (b + q)) ≈⟨ sym (+-assoc a p (b + q)) ⟩
    (a + p) + (b + q) ∎

series-scale : ∀ K a (c : ℕ → Carrier) z → series K (λ k → a * c k) z ≈ a * series K c z
series-scale zero a c z = sym (zeroʳ a)
series-scale (suc K) a c z = begin
  a * c zero + z * series K (λ k → a * c (suc k)) z
    ≈⟨ +-cong refl (*-cong refl (series-scale K a _ z)) ⟩
  a * c zero + z * (a * series K c′ z)
    ≈⟨ +-cong refl (trans (sym (*-assoc z a _)) (trans (*-cong (*-comm z a) refl) (*-assoc a z _))) ⟩
  a * c zero + a * (z * series K c′ z)
    ≈⟨ sym (distribˡ a _ _) ⟩
  a * (c zero + z * series K c′ z) ∎
  where c′ = λ k → c (suc k)

-- A coefficient sequence vanishing from K on can be cut at K.
series-extend : ∀ K (c : ℕ → Carrier) z → c K ≈ 0# → series (suc K) c z ≈ series K c z
series-extend zero c z c0 = trans (+-cong c0 (zeroˡ-sym z)) (+-identityʳ 0#)
  where
  zeroˡ-sym : ∀ z → z * 0# ≈ 0#
  zeroˡ-sym z = zeroʳ z
series-extend (suc K) c z cK = +-cong refl (*-cong refl (series-extend K (λ k → c (suc k)) z cK))

-- eₖ(x) = 0 for k > J.
elementary-above : ∀ {J} (x : Fin J → Carrier) k → J ℕ.< k → elementary k x ≈ 0#
elementary-above {zero} x (suc k) _ = refl
elementary-above {suc J} x (suc k) (ℕ.s≤s J<k) =
  trans (+-cong (elementary-above x′ (suc k) (ℕ.m<n⇒m<1+n J<k))
                (trans (*-cong refl (elementary-above x′ k J<k)) (zeroʳ _))) (+-identityʳ 0#)
  where
  x′ = λ j → x (suc j)

-- Σ_{k ≤ J} eₖ(x)·zᵏ = Π_j (1 + xⱼ·z).
generating : ∀ {J} (x : Fin J → Carrier) z → series (suc J) (λ k → elementary k x) z ≈ product x z
generating {zero} x z = trans (+-cong refl (zeroʳ z)) (+-identityʳ 1#)
generating {suc J} x z = begin
  series (suc (suc J)) (λ k → elementary k x) z
    ≈⟨ series-cong (suc (suc J)) recur z ⟩
  series (suc (suc J)) (λ k → elementary k x′ + x zero * shifted k) z
    ≈⟨ series-+ (suc (suc J)) (λ k → elementary k x′) (λ k → x zero * shifted k) z ⟩
  series (suc (suc J)) (λ k → elementary k x′) z + series (suc (suc J)) (λ k → x zero * shifted k) z
    ≈⟨ +-cong (series-extend (suc J) (λ k → elementary k x′) z (elementary-above x′ (suc J) (ℕ.n<1+n J))) (series-scale (suc (suc J)) (x zero) shifted z) ⟩
  series (suc J) (λ k → elementary k x′) z + x zero * (0# + z * series (suc J) (λ k → elementary k x′) z)
    ≈⟨ +-cong (generating x′ z) (*-cong refl (trans (+-identityˡ _) (*-cong refl (generating x′ z)))) ⟩
  product x′ z + x zero * (z * product x′ z)
    ≈⟨ +-cong (sym (*-identityˡ _)) (sym (*-assoc (x zero) z _)) ⟩
  1# * product x′ z + (x zero * z) * product x′ z
    ≈⟨ sym (distribʳ _ 1# (x zero * z)) ⟩
  (1# + x zero * z) * product x′ z ∎
  where
  x′ = λ j → x (suc j)
  shifted : ℕ → Carrier
  shifted zero = 0#
  shifted (suc k) = elementary k x′
  recur : ∀ k → elementary k x ≈ elementary k x′ + x zero * shifted k
  recur zero = sym (trans (+-cong refl (zeroʳ (x zero))) (+-identityʳ 1#))
  recur (suc k) = refl
