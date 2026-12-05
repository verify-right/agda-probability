{-# OPTIONS --safe --without-K #-}
-- Bounds on fuel exhaustion of the rejection sampler
-- (`Probability.RejectionSampling`). The exact count `exhausted` depends on
-- how many values are already present. Here it is compared with a sampler
-- that skips each draw with a fixed worst-case count ρ (`worst`), then:
--
-- * `subadditive`: splitting the fuel and the work, failure of the whole
--   needs failure of one part;
-- * `block`: n values with f draws each fail on at most n·ρ^f·N^((n−1)f)
--   of the N^(nf) sequences, i.e. with probability ≤ n·(ρ/N)^f;
-- * `bernoulli`: ρ^f·(ρ + f·δ) ≤ ρ·(ρ + δ)^f (Bernoulli's inequality,
--   integer form);
-- * `certify`: a numeric check c·n·ρ^f ≤ N^f bounds failure by 1/c;
-- * `vanishing`: if ρ < N, then for every b some fuel makes the
--   exhaustion probability at most 1/b, with the fuel given explicitly.
module Probability.RejectionBounds where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_; _<_; z≤n; s≤s; NonZero; >-nonZero)
open import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; sum)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Probability.RejectionSampling using (module Counts)

-- a·A + (N − a)·B ≤ ρ·A + (N − ρ)·B when a ≤ ρ ≤ N and B ≤ A.
mix : ∀ {a ρ N} A B → a ≤ ρ → ρ ≤ N → B ≤ A → a * A + (N ∸ a) * B ≤ ρ * A + (N ∸ ρ) * B
mix {a} {ρ} {N} A B a≤ρ ρ≤N B≤A with m≤n⇒∃[o]m+o≡n a≤ρ | m≤n⇒∃[o]m+o≡n ρ≤N
... | e , refl | f , refl = begin
  a * A + (a + e + f ∸ a) * B      ≡⟨ cong (λ x → a * A + x * B) (trans (cong (_∸ a) (+-assoc a e f)) (m+n∸m≡n a (e + f))) ⟩
  a * A + (e + f) * B              ≡⟨ re₁ a e f A B ⟩
  a * A + e * B + f * B            ≤⟨ +-monoˡ-≤ (f * B) (+-monoʳ-≤ (a * A) (*-monoʳ-≤ e B≤A)) ⟩
  a * A + e * A + f * B            ≡⟨ re₂ a e f A B ⟩
  (a + e) * A + f * B              ≡⟨ cong (λ x → (a + e) * A + x * B) (sym (m+n∸m≡n (a + e) f)) ⟩
  (a + e) * A + (a + e + f ∸ (a + e)) * B ∎
  where
  open ≤-Reasoning
  re₁ : ∀ a e f A B → a * A + (e + f) * B ≡ a * A + e * B + f * B
  re₁ = solve-∀
  re₂ : ∀ a e f A B → a * A + e * A + f * B ≡ (a + e) * A + f * B
  re₂ = solve-∀

-- Integer form of Bernoulli's inequality.
bernoulli : ∀ ρ δ f → ρ ^ f * (ρ + f * δ) ≤ ρ * (ρ + δ) ^ f
bernoulli ρ δ zero = ≤-reflexive (trans (+-identityʳ _) (trans (cong (ρ +_) refl) (trans (+-identityʳ ρ) (sym (*-identityʳ ρ)))))
bernoulli ρ δ (suc f) = begin
  ρ * ρ ^ f * (ρ + (δ + f * δ))                     ≡⟨ re₁ ρ δ (f * δ) (ρ ^ f) ⟩
  ρ ^ f * (ρ * (ρ + f * δ) + ρ * δ)                 ≤⟨ m≤m+n _ _ ⟩
  ρ ^ f * (ρ * (ρ + f * δ) + ρ * δ) + ρ ^ f * (f * δ) * δ ≡⟨ re₂ ρ δ (f * δ) (ρ ^ f) ⟩
  (ρ + δ) * (ρ ^ f * (ρ + f * δ))                   ≤⟨ *-monoʳ-≤ (ρ + δ) (bernoulli ρ δ f) ⟩
  (ρ + δ) * (ρ * (ρ + δ) ^ f)                       ≡⟨ re₃ ρ δ ((ρ + δ) ^ f) ⟩
  ρ * ((ρ + δ) * (ρ + δ) ^ f)                       ∎
  where
  open ≤-Reasoning
  re₁ : ∀ ρ δ x p → ρ * p * (ρ + (δ + x)) ≡ p * (ρ * (ρ + x) + ρ * δ)
  re₁ = solve-∀
  re₂ : ∀ ρ δ x p → p * (ρ * (ρ + x) + ρ * δ) + p * x * δ ≡ (ρ + δ) * (p * (ρ + x))
  re₂ = solve-∀
  re₃ : ∀ ρ δ q → (ρ + δ) * (ρ * q) ≡ ρ * ((ρ + δ) * q)
  re₃ = solve-∀

-- For ρ < N and any c, some fuel f gives c·ρ^f ≤ N^f.
geometric-small : ∀ ρ δ c → 1 ≤ δ → Σ ℕ λ f → c * ρ ^ f ≤ (ρ + δ) ^ f
geometric-small zero δ c _ = 1 , subst (_≤ (δ ^ 1)) (sym (*-zeroʳ c)) z≤n
geometric-small (suc r) δ c 1≤δ = f , *-cancelʳ-≤ (c * ρ ^ f) ((ρ + δ) ^ f) ρ (begin
  c * ρ ^ f * ρ             ≡⟨ re c ρ (ρ ^ f) ⟩
  ρ ^ f * (f * 1)           ≤⟨ *-monoʳ-≤ (ρ ^ f) (*-monoʳ-≤ f 1≤δ) ⟩
  ρ ^ f * (f * δ)           ≤⟨ m≤n+m _ (ρ ^ f * ρ) ⟩
  ρ ^ f * ρ + ρ ^ f * (f * δ) ≡⟨ sym (*-distribˡ-+ (ρ ^ f) ρ (f * δ)) ⟩
  ρ ^ f * (ρ + f * δ)       ≤⟨ bernoulli ρ δ f ⟩
  ρ * (ρ + δ) ^ f           ≡⟨ *-comm ρ _ ⟩
  (ρ + δ) ^ f * ρ           ∎)
  where
  open ≤-Reasoning
  ρ = suc r
  f = c * ρ
  re : ∀ c ρ p → c * p * ρ ≡ p * ((c * ρ) * 1)
  re = solve-∀

------------------------------------------------------------------------
-- A sampler with a fixed skip count ρ ≤ N.

module Worst (N ρ : ℕ) (ρ≤N : ρ ≤ N) where

  worst : ℕ → ℕ → ℕ
  worst F zero = 0
  worst zero (suc n) = 1
  worst (suc F) (suc n) = ρ * worst F (suc n) + (N ∸ ρ) * worst F n

  more-work : ∀ F n → worst F n ≤ worst F (suc n)
  more-work F zero = z≤n
  more-work zero (suc n) = ≤-refl
  more-work (suc F) (suc n) = +-mono-≤ (*-monoʳ-≤ ρ (more-work F (suc n))) (*-monoʳ-≤ (N ∸ ρ) (more-work F n))

  private
    split-N : ∀ x → ρ * x + (N ∸ ρ) * x ≡ N * x
    split-N x = trans (sym (*-distribʳ-+ x ρ (N ∸ ρ))) (cong (_* x) (m+[n∸m]≡n ρ≤N))

  at-most-all : ∀ F n → worst F n ≤ N ^ F
  at-most-all F zero = z≤n
  at-most-all zero (suc n) = ≤-refl
  at-most-all (suc F) (suc n) = ≤-trans (+-mono-≤ (*-monoʳ-≤ ρ (at-most-all F (suc n))) (*-monoʳ-≤ (N ∸ ρ) (at-most-all F n)))
                                        (≤-reflexive (split-N (N ^ F)))

  more-fuel : ∀ F₁ F₂ n → worst (F₁ + F₂) n ≤ N ^ F₁ * worst F₂ n
  more-fuel zero F₂ n = ≤-reflexive (sym (+-identityʳ _))
  more-fuel (suc F₁) F₂ zero = z≤n
  more-fuel (suc F₁) F₂ (suc n) = begin
    ρ * worst (F₁ + F₂) (suc n) + (N ∸ ρ) * worst (F₁ + F₂) n
      ≤⟨ +-monoʳ-≤ _ (*-monoʳ-≤ (N ∸ ρ) (more-work (F₁ + F₂) n)) ⟩
    ρ * worst (F₁ + F₂) (suc n) + (N ∸ ρ) * worst (F₁ + F₂) (suc n)
      ≡⟨ split-N _ ⟩
    N * worst (F₁ + F₂) (suc n)
      ≤⟨ *-monoʳ-≤ N (more-fuel F₁ F₂ (suc n)) ⟩
    N * (N ^ F₁ * worst F₂ (suc n))
      ≡⟨ sym (*-assoc N (N ^ F₁) _) ⟩
    N * N ^ F₁ * worst F₂ (suc n) ∎
    where open ≤-Reasoning

  subadditive : ∀ F₁ F₂ n₁ n₂ → worst (F₁ + F₂) (n₁ + n₂) ≤ worst F₁ n₁ * N ^ F₂ + N ^ F₁ * worst F₂ n₂
  subadditive F₁ F₂ zero n₂ = more-fuel F₁ F₂ n₂
  subadditive zero F₂ (suc n₁) n₂ = ≤-trans (at-most-all F₂ (suc n₁ + n₂)) (≤-trans (≤-reflexive (sym (*-identityˡ (N ^ F₂)))) (m≤m+n _ _))
  subadditive (suc F₁) F₂ (suc n₁) n₂ = begin
    ρ * worst (F₁ + F₂) (suc n₁ + n₂) + (N ∸ ρ) * worst (F₁ + F₂) (n₁ + n₂)
      ≤⟨ +-mono-≤ (*-monoʳ-≤ ρ (subadditive F₁ F₂ (suc n₁) n₂)) (*-monoʳ-≤ (N ∸ ρ) (subadditive F₁ F₂ n₁ n₂)) ⟩
    ρ * (a₁ * P + Q * w) + (N ∸ ρ) * (a₀ * P + Q * w)
      ≡⟨ re ρ (N ∸ ρ) a₁ a₀ P (Q * w) ⟩
    (ρ * a₁ + (N ∸ ρ) * a₀) * P + (ρ * (Q * w) + (N ∸ ρ) * (Q * w))
      ≡⟨ cong ((ρ * a₁ + (N ∸ ρ) * a₀) * P +_) (trans (split-N (Q * w)) (sym (*-assoc N Q w))) ⟩
    (ρ * a₁ + (N ∸ ρ) * a₀) * P + N * Q * w ∎
    where
    open ≤-Reasoning
    a₁ = worst F₁ (suc n₁)
    a₀ = worst F₁ n₁
    P = N ^ F₂
    Q = N ^ F₁
    w = worst F₂ n₂
    re : ∀ x y a₁ a₀ P q → x * (a₁ * P + q) + y * (a₀ * P + q) ≡ (x * a₁ + y * a₀) * P + (x * q + y * q)
    re = solve-∀

  one : ∀ f → worst f 1 ≡ ρ ^ f
  one zero = refl
  one (suc f) = trans (cong₂ _+_ (cong (ρ *_) (one f)) (*-zeroʳ (N ∸ ρ))) (+-identityʳ _)

  -- n values with f draws each.
  block : ∀ f n → worst (n * f) n * N ^ f ≤ n * ρ ^ f * N ^ (n * f)
  block f zero = z≤n
  block f (suc n) = begin
    worst (f + n * f) (1 + n) * N ^ f
      ≤⟨ *-monoˡ-≤ (N ^ f) (subadditive f (n * f) 1 n) ⟩
    (worst f 1 * N ^ (n * f) + N ^ f * worst (n * f) n) * N ^ f
      ≡⟨ cong (λ x → (x * N ^ (n * f) + N ^ f * worst (n * f) n) * N ^ f) (one f) ⟩
    (ρ ^ f * N ^ (n * f) + N ^ f * worst (n * f) n) * N ^ f
      ≡⟨ re (ρ ^ f) (N ^ (n * f)) (N ^ f) (worst (n * f) n) ⟩
    ρ ^ f * N ^ (n * f) * N ^ f + N ^ f * (worst (n * f) n * N ^ f)
      ≤⟨ +-monoʳ-≤ _ (*-monoʳ-≤ (N ^ f) (block f n)) ⟩
    ρ ^ f * N ^ (n * f) * N ^ f + N ^ f * (n * ρ ^ f * N ^ (n * f))
      ≡⟨ re′ n (ρ ^ f) (N ^ f) (N ^ (n * f)) ⟩
    suc n * ρ ^ f * (N ^ f * N ^ (n * f))
      ≡⟨ cong (suc n * ρ ^ f *_) (sym (^-distribˡ-+-* N f (n * f))) ⟩
    suc n * ρ ^ f * N ^ (f + n * f) ∎
    where
    open ≤-Reasoning
    re : ∀ r P Q w → (r * P + Q * w) * Q ≡ r * P * Q + Q * (w * Q)
    re = solve-∀
    re′ : ∀ n r Q P → r * P * Q + Q * (n * r * P) ≡ (1 + n) * r * (Q * P)
    re′ = solve-∀

  -- Certificate: if c·n·ρ^f ≤ N^f, then failure of n values with fuel n·f
  -- has probability at most 1/c.
  certify : ∀ c n f .{{_ : NonZero N}} → c * n * ρ ^ f ≤ N ^ f → c * worst (n * f) n ≤ N ^ (n * f)
  certify c n f small = *-cancelʳ-≤ (c * worst (n * f) n) (N ^ (n * f)) (N ^ f) {{nz}} (begin
    c * worst (n * f) n * N ^ f       ≡⟨ *-assoc c _ _ ⟩
    c * (worst (n * f) n * N ^ f)     ≤⟨ *-monoʳ-≤ c (block f n) ⟩
    c * (n * ρ ^ f * N ^ (n * f))     ≡⟨ re c n (ρ ^ f) (N ^ (n * f)) ⟩
    c * n * ρ ^ f * N ^ (n * f)       ≤⟨ *-monoˡ-≤ (N ^ (n * f)) small ⟩
    N ^ f * N ^ (n * f)               ≡⟨ *-comm (N ^ f) _ ⟩
    N ^ (n * f) * N ^ f               ∎)
    where
    open ≤-Reasoning
    re : ∀ c n r P → c * (n * r * P) ≡ c * n * r * P
    re = solve-∀
    nz : NonZero (N ^ f)
    nz = >-nonZero (m^n>0 N f)

  -- If ρ < N, then for every b the fuel n·f makes failure at most 1/b.
  vanishing : ∀ δ → ρ + δ ≡ N → 1 ≤ δ → ∀ b n → Σ ℕ λ f → b * worst (n * f) n ≤ N ^ (n * f)
  vanishing δ eq 1≤δ b n with geometric-small ρ δ (b * n) 1≤δ
  ... | f , small = f , certify b n f {{>-nonZero (subst (0 <_) eq (≤-trans 1≤δ (m≤n+m δ ρ)))}}
                          (subst (λ x → b * n * ρ ^ f ≤ x ^ f) eq small)

------------------------------------------------------------------------
-- The sampler's exact exhaustion count is at most the worst-case count.

module Compare (N M k : ℕ) (fits : k * M ≤ N) where
  open Counts N M k

  good≤N : ∀ i → good i ≤ N
  good≤N i = ≤-trans (*-monoʳ-≤ k (m∸n≤m M i)) fits

  good-bad : ∀ i → good i ≡ N ∸ bad i
  good-bad i = sym (m∸[m∸n]≡n (good≤N i))

  bad-mono : ∀ {i j} → i ≤ j → bad i ≤ bad j
  bad-mono i≤j = ∸-monoʳ-≤ N (*-monoʳ-≤ k (∸-monoʳ-≤ M i≤j))

  module _ (W : ℕ) where
    ρ = bad (W ∸ 1)
    open Worst N ρ (m∸n≤m N (good (W ∸ 1)))

    -- Every phase needs at most W values.
    exhausted≤worst : ∀ F i n ms → i + n ≤ W → All (_≤ W) ms → exhausted F i n ms ≤ worst F (n + sum ms)
    exhausted≤worst F i zero [] _ _ = z≤n
    exhausted≤worst F i zero (m ∷ ms) _ (m≤W ∷ all) = exhausted≤worst F 0 m ms m≤W all
    exhausted≤worst zero i (suc n) ms _ _ = ≤-refl
    exhausted≤worst (suc F) i (suc n) ms i+n≤W all = begin
      bad i * exhausted F i (suc n) ms + good i * exhausted F (suc i) n ms
        ≤⟨ +-mono-≤ (*-monoʳ-≤ (bad i) (exhausted≤worst F i (suc n) ms i+n≤W all))
                    (*-monoʳ-≤ (good i) (exhausted≤worst F (suc i) n ms (≤-trans (≤-reflexive (sym (+-suc i n))) i+n≤W) all)) ⟩
      bad i * A + good i * B
        ≡⟨ cong (λ g → bad i * A + g * B) (good-bad i) ⟩
      bad i * A + (N ∸ bad i) * B
        ≤⟨ mix A B (bad-mono i<W) (m∸n≤m N (good (W ∸ 1))) (more-work F (n + sum ms)) ⟩
      ρ * A + (N ∸ ρ) * B ∎
      where
      open ≤-Reasoning
      A = worst F (suc n + sum ms)
      B = worst F (n + sum ms)
      i<W : i ≤ W ∸ 1
      i<W = lt (≤-trans (s≤s (m≤m+n i n)) (≤-trans (≤-reflexive (sym (+-suc i n))) i+n≤W))
        where
        lt : ∀ {i W} → i < W → i ≤ W ∸ 1
        lt {W = suc w} (s≤s p) = p
