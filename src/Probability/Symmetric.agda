{-# OPTIONS --safe --without-K #-}
-- Symmetric distributions under sums, products and signed inner products.
--
-- A finite distribution is a list of (value, weight) pairs with weights in
-- ℕ (counts over a common denominator); E D g = Σ w·g(v). Two
-- distributions are equal (≐) when they give every g : A → ℕ the same
-- expectation. For independent draws a ← D₁, b ← D₂ we write
-- D₁ ⊕ D₂, D₁ ⊖ D₂, D₁ ⊗ D₂ for the laws of a + b, a − b, a·b.
--
-- D is symmetric when D ≐ −D. Over any ring (`Ring`):
--   * `⊗-symmetricʳ`: if D₂ is symmetric, D₁ ⊗ D₂ is symmetric for EVERY D₁
--     (−(ab) = a(−b)); likewise on the left;
--   * `⊕-symmetric`: sums of independent symmetric laws are symmetric;
--   * `⊖≐⊕`: if D₂ is symmetric then D₁ ⊖ D₂ ≐ D₁ ⊕ D₂;
--   * `signed`: hence a signed inner product Σ ±aᵢbᵢ with every bᵢ (or
--     every aᵢ) symmetric has the law of the unsigned one, whatever the
--     signs.
-- ePrint 2025/1562 (Barbosa–Kannwischer–Lim–Schwabe–Strub), §5.1, asks for
-- "good" laws (symmetric and Pr[0] < 1) and a field. Symmetry alone
-- suffices for the sign elimination, over every ring, and one symmetric
-- factor suffices for products. In Theorem 5.3 the coefficient i of
-- ⟨s, c_u⟩ has law ⟨B, D_cu⟩^{k(i+1)} ⊖ ⟨B, D_cu⟩^{k(255−i)}; B (centered
-- binomial) is symmetric, so each term B·c is symmetric although D_cu is
-- not, and the law is ⟨B, D_cu⟩^{256k} for every i.
-- Nontriviality is not preserved (`Counterexamples`): over 𝔽₂ the good law
-- δ₁ gives δ₁ ⊕ δ₁ = δ₀, and over ℤ/4 the good law δ₂ gives δ₂ ⊗ δ₂ = δ₀.
module Probability.Symmetric where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map; cartesianProductWith)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.ListTotals using (total-scale; total-map)

Dist : Set → Set
Dist A = List (A × ℕ)

E : ∀ {A : Set} → Dist A → (A → ℕ) → ℕ
E D g = total (λ p → proj₂ p * g (proj₁ p)) D

infix 4 _≐_
_≐_ : ∀ {A : Set} → Dist A → Dist A → Set
D ≐ D′ = ∀ g → E D g ≡ E D′ g

≐-trans : ∀ {A : Set} (D D′ D″ : Dist A) → D ≐ D′ → D′ ≐ D″ → D ≐ D″
≐-trans D D′ D″ e e′ g = trans (e g) (e′ g)

≐-sym : ∀ {A : Set} {D D′ : Dist A} → D ≐ D′ → D′ ≐ D
≐-sym e g = sym (e g)

-- Pushforward.
push : ∀ {A B : Set} → (A → B) → Dist A → Dist B
push f = map (λ p → f (proj₁ p) , proj₂ p)

E-push : ∀ {A B : Set} (f : A → B) D g → E (push f D) g ≡ E D (λ a → g (f a))
E-push f D g = total-map (λ p → proj₂ p * g (proj₁ p)) (λ p → f (proj₁ p) , proj₂ p) D

push-cong : ∀ {A B : Set} (f : A → B) {D D′} → D ≐ D′ → push f D ≐ push f D′
push-cong f {D} {D′} e g = trans (E-push f D g) (trans (e (λ a → g (f a))) (sym (E-push f D′ g)))

-- Independent combination.
combine : ∀ {A B C : Set} → (A → B → C) → Dist A → Dist B → Dist C
combine op [] D₂ = []
combine op ((a , w) ∷ D₁) D₂ = map (λ q → op a (proj₁ q) , w * proj₂ q) D₂ ++ combine op D₁ D₂
  where open Data.List.Base using (_++_)
        import Data.List.Base

private
  total-++ : ∀ {A : Set} (g : A → ℕ) xs ys → total g (xs Data.List.Base.++ ys) ≡ total g xs + total g ys
  total-++ g [] ys = refl
  total-++ g (x ∷ xs) ys = trans (cong (g x +_) (total-++ g xs ys)) (sym (NP.+-assoc (g x) _ _))
  import Data.List.Base

-- E over independent pairs is an iterated expectation.
E-combine : ∀ {A B C : Set} (op : A → B → C) D₁ D₂ g →
  E (combine op D₁ D₂) g ≡ E D₁ (λ a → E D₂ (λ b → g (op a b)))
E-combine op [] D₂ g = refl
E-combine op ((a , w) ∷ D₁) D₂ g =
  trans (total-++ _ (map (λ q → op a (proj₁ q) , w * proj₂ q) D₂) (combine op D₁ D₂))
    (cong₂ _+_ (trans (total-map (λ p → proj₂ p * g (proj₁ p)) (λ q → op a (proj₁ q) , w * proj₂ q) D₂)
                 (trans (total-cong (λ q → NP.*-assoc w (proj₂ q) (g (op a (proj₁ q)))) D₂)
                        (total-scale w (λ q → proj₂ q * g (op a (proj₁ q))) D₂)))
               (E-combine op D₁ D₂ g))

E-cong : ∀ {A : Set} (D : Dist A) {g h : A → ℕ} → (∀ a → g a ≡ h a) → E D g ≡ E D h
E-cong D e = total-cong (λ p → cong (proj₂ p *_) (e (proj₁ p))) D

combine-cong : ∀ {A B C : Set} (op : A → B → C) D₁ D₁′ D₂ D₂′ → D₁ ≐ D₁′ → D₂ ≐ D₂′ →
  combine op D₁ D₂ ≐ combine op D₁′ D₂′
combine-cong op D₁ D₁′ D₂ D₂′ e₁ e₂ g =
  trans (E-combine op D₁ D₂ g) (trans (E-cong D₁ (λ a → e₂ (λ b → g (op a b))))
    (trans (e₁ _) (sym (E-combine op D₁′ D₂′ g))))

------------------------------------------------------------------------
-- Rings.

open import Algebra.Bundles using (RawRing)
open import Level using (0ℓ)

module Ring (R : RawRing 0ℓ 0ℓ) where
  open RawRing R using (Carrier; -_; 0#) renaming (_+_ to _⊞_; _*_ to _⊠_)

  -- Laws needed: −(a + b) = −a + −b, −(ab) = a(−b) = (−a)b, a − b = a + (−b).
  module Laws (neg-+ : ∀ a b → - (a ⊞ b) ≡ (- a) ⊞ (- b))
              (neg-*ʳ : ∀ a b → - (a ⊠ b) ≡ a ⊠ (- b))
              (neg-*ˡ : ∀ a b → - (a ⊠ b) ≡ (- a) ⊠ b) where

    _⊕_ _⊗_ _⊖_ : Dist Carrier → Dist Carrier → Dist Carrier
    D₁ ⊕ D₂ = combine _⊞_ D₁ D₂
    D₁ ⊗ D₂ = combine _⊠_ D₁ D₂
    D₁ ⊖ D₂ = combine (λ a b → a ⊞ (- b)) D₁ D₂

    negate : Dist Carrier → Dist Carrier
    negate = push -_

    Symmetric : Dist Carrier → Set
    Symmetric D = negate D ≐ D

    ⊗-symmetricʳ : ∀ D₁ {D₂} → Symmetric D₂ → Symmetric (D₁ ⊗ D₂)
    ⊗-symmetricʳ D₁ {D₂} s g = begin
      E (negate (D₁ ⊗ D₂)) g                          ≡⟨ E-push -_ (D₁ ⊗ D₂) g ⟩
      E (D₁ ⊗ D₂) (λ c → g (- c))                     ≡⟨ E-combine _⊠_ D₁ D₂ _ ⟩
      E D₁ (λ a → E D₂ (λ b → g (- (a ⊠ b))))         ≡⟨ E-cong D₁ (λ a → E-cong D₂ (λ b → cong g (neg-*ʳ a b))) ⟩
      E D₁ (λ a → E D₂ (λ b → g (a ⊠ (- b))))         ≡⟨ E-cong D₁ (λ a → trans (sym (E-push -_ D₂ (λ b → g (a ⊠ b)))) (s (λ b → g (a ⊠ b)))) ⟩
      E D₁ (λ a → E D₂ (λ b → g (a ⊠ b)))             ≡⟨ sym (E-combine _⊠_ D₁ D₂ g) ⟩
      E (D₁ ⊗ D₂) g ∎
      where open Relation.Binary.PropositionalEquality.≡-Reasoning
            import Relation.Binary.PropositionalEquality

    ⊗-symmetricˡ : ∀ {D₁} D₂ → Symmetric D₁ → Symmetric (D₁ ⊗ D₂)
    ⊗-symmetricˡ {D₁} D₂ s g = begin
      E (negate (D₁ ⊗ D₂)) g                          ≡⟨ E-push -_ (D₁ ⊗ D₂) g ⟩
      E (D₁ ⊗ D₂) (λ c → g (- c))                     ≡⟨ E-combine _⊠_ D₁ D₂ _ ⟩
      E D₁ (λ a → E D₂ (λ b → g (- (a ⊠ b))))         ≡⟨ E-cong D₁ (λ a → E-cong D₂ (λ b → cong g (neg-*ˡ a b))) ⟩
      E D₁ (λ a → E D₂ (λ b → g ((- a) ⊠ b)))         ≡⟨ sym (E-push -_ D₁ (λ a → E D₂ (λ b → g (a ⊠ b)))) ⟩
      E (negate D₁) (λ a → E D₂ (λ b → g (a ⊠ b)))    ≡⟨ s _ ⟩
      E D₁ (λ a → E D₂ (λ b → g (a ⊠ b)))             ≡⟨ sym (E-combine _⊠_ D₁ D₂ g) ⟩
      E (D₁ ⊗ D₂) g ∎
      where open Relation.Binary.PropositionalEquality.≡-Reasoning
            import Relation.Binary.PropositionalEquality

    ⊕-symmetric : ∀ {D₁ D₂} → Symmetric D₁ → Symmetric D₂ → Symmetric (D₁ ⊕ D₂)
    ⊕-symmetric {D₁} {D₂} s₁ s₂ g = begin
      E (negate (D₁ ⊕ D₂)) g                               ≡⟨ E-push -_ (D₁ ⊕ D₂) g ⟩
      E (D₁ ⊕ D₂) (λ c → g (- c))                          ≡⟨ E-combine _⊞_ D₁ D₂ _ ⟩
      E D₁ (λ a → E D₂ (λ b → g (- (a ⊞ b))))              ≡⟨ E-cong D₁ (λ a → E-cong D₂ (λ b → cong g (neg-+ a b))) ⟩
      E D₁ (λ a → E D₂ (λ b → g ((- a) ⊞ (- b))))          ≡⟨ E-cong D₁ (λ a → trans (sym (E-push -_ D₂ (λ b → g ((- a) ⊞ b)))) (s₂ _)) ⟩
      E D₁ (λ a → E D₂ (λ b → g ((- a) ⊞ b)))              ≡⟨ sym (E-push -_ D₁ (λ a → E D₂ (λ b → g (a ⊞ b)))) ⟩
      E (negate D₁) (λ a → E D₂ (λ b → g (a ⊞ b)))         ≡⟨ s₁ _ ⟩
      E D₁ (λ a → E D₂ (λ b → g (a ⊞ b)))                  ≡⟨ sym (E-combine _⊞_ D₁ D₂ g) ⟩
      E (D₁ ⊕ D₂) g ∎
      where open Relation.Binary.PropositionalEquality.≡-Reasoning
            import Relation.Binary.PropositionalEquality

    -- Subtracting an independent symmetric variable is adding it.
    ⊖≐⊕ : ∀ D₁ {D₂} → Symmetric D₂ → D₁ ⊖ D₂ ≐ D₁ ⊕ D₂
    ⊖≐⊕ D₁ {D₂} s g = trans (E-combine _ D₁ D₂ g)
      (trans (E-cong D₁ (λ a → trans (sym (E-push -_ D₂ (λ b → g (a ⊞ b)))) (s (λ b → g (a ⊞ b)))))
        (sym (E-combine _⊞_ D₁ D₂ g)))

    -- Signed inner products: Σᵢ ±(aᵢ·bᵢ), all terms independent.
    data Sign : Set where plus minus : Sign

    signed : List (Sign × Dist Carrier × Dist Carrier) → Dist Carrier
    signed [] = (0# , 1) ∷ []
    signed ((plus , A , B) ∷ ts) = signed ts ⊕ (A ⊗ B)
    signed ((minus , A , B) ∷ ts) = signed ts ⊖ (A ⊗ B)

    unsigned : List (Sign × Dist Carrier × Dist Carrier) → Dist Carrier
    unsigned [] = (0# , 1) ∷ []
    unsigned ((_ , A , B) ∷ ts) = unsigned ts ⊕ (A ⊗ B)

    open import Data.List.Relation.Unary.All using (All; []; _∷_)

    -- If every right factor is symmetric, the signs do not matter.
    signs-vanish : ∀ ts → All (λ t → Symmetric (proj₂ (proj₂ t))) ts → signed ts ≐ unsigned ts
    signs-vanish [] [] g = refl
    signs-vanish ((plus , A , B) ∷ ts) (s ∷ ss) = combine-cong _⊞_ (signed ts) (unsigned ts) (A ⊗ B) (A ⊗ B) (signs-vanish ts ss) (λ _ → refl)
    signs-vanish ((minus , A , B) ∷ ts) (s ∷ ss) =
      ≐-trans (signed ts ⊖ (A ⊗ B)) (signed ts ⊕ (A ⊗ B)) (unsigned ts ⊕ (A ⊗ B))
        (⊖≐⊕ (signed ts) (⊗-symmetricʳ A s)) (combine-cong _⊞_ (signed ts) (unsigned ts) (A ⊗ B) (A ⊗ B) (signs-vanish ts ss) (λ _ → refl))

    -- The same when every left factor is symmetric. 2025/1562 Theorem 5.4
    -- (ML-KEM heuristic noise): B symmetric makes each ⟨B, B ⊕ D_cu⟩ term
    -- symmetric, so the law of coefficient i is the same for all i even
    -- though D_cu is not symmetric. Theorem 5.2 (FrodoKEM,
    -- ⟨X, X⟩ⁿ ⊖ ⟨X, X⟩ⁿ ⊕ X) is `signs-vanish` with X symmetric: no field
    -- is needed, so the ⊖ there can also be removed.
    signs-vanishˡ : ∀ ts → All (λ t → Symmetric (proj₁ (proj₂ t))) ts → signed ts ≐ unsigned ts
    signs-vanishˡ [] [] g = refl
    signs-vanishˡ ((plus , A , B) ∷ ts) (s ∷ ss) = combine-cong _⊞_ (signed ts) (unsigned ts) (A ⊗ B) (A ⊗ B) (signs-vanishˡ ts ss) (λ _ → refl)
    signs-vanishˡ ((minus , A , B) ∷ ts) (s ∷ ss) =
      ≐-trans (signed ts ⊖ (A ⊗ B)) (signed ts ⊕ (A ⊗ B)) (unsigned ts ⊕ (A ⊗ B))
        (⊖≐⊕ (signed ts) (⊗-symmetricˡ {A} B s)) (combine-cong _⊞_ (signed ts) (unsigned ts) (A ⊗ B) (A ⊗ B) (signs-vanishˡ ts ss) (λ _ → refl))

------------------------------------------------------------------------
-- "Good" (symmetric with Pr[0] < 1) is not preserved without a field.

module Counterexamples where
  open import Data.Bool.Base using (Bool; true; false; _xor_)
  open import Data.Nat.Base using (_%_; _∸_)

  -- 𝔽₂: δ₁ is symmetric (−1 = 1) and nonzero, but δ₁ ⊕ δ₁ = δ₀.
  δ₁ : Dist Bool
  δ₁ = (true , 1) ∷ []

  f₂-symmetric : push (λ b → b) δ₁ ≡ δ₁
  f₂-symmetric = refl

  f₂-sum : combine _xor_ δ₁ δ₁ ≡ (false , 1) ∷ []
  f₂-sum = refl

  -- ℤ/4 as {0, 1, 2, 3}: δ₂ is symmetric (−2 = 2) and nonzero, but δ₂ ⊗ δ₂ = δ₀.
  neg₄ : ℕ → ℕ
  neg₄ a = (4 ∸ a) % 4

  mul₄ : ℕ → ℕ → ℕ
  mul₄ a b = (a * b) % 4

  δ₂ : Dist ℕ
  δ₂ = (2 , 1) ∷ []

  z₄-symmetric : push neg₄ δ₂ ≡ δ₂
  z₄-symmetric = refl

  z₄-product : combine mul₄ δ₂ δ₂ ≡ (0 , 1) ∷ []
  z₄-product = refl
