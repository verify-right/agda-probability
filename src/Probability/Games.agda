{-# OPTIONS --safe --without-K #-}
-- Identical until bad: the basic step of game hopping, for finite laws.
--
-- Games G₀, G₁ are events on the same weighted list of random coins; bad
-- is an event. If G₀ and G₁ agree whenever bad fails, then
--   Pr[G₀] ≤ Pr[G₁] + Pr[bad]      (`until-bad`),
-- and symmetrically, so |Pr[G₀] − Pr[G₁]| ≤ Pr[bad]. Hops compose
-- (`hops`): along a list of games with bad events bᵢ between consecutive
-- games, Pr[first] ≤ Pr[last] + Σᵢ Pr[bᵢ], so losses add. Reference:
-- Bellare and Rogaway, "The security of triple encryption and a framework
-- for code-based game-playing proofs", EUROCRYPT 2006 (the fundamental
-- lemma of game playing), here for explicit finite coins.
module Probability.Games where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (total; total-+; total-cong)
open import Probability.Finite using (total-mono)

[_] : Bool → ℕ
[ true ] = 1
[ false ] = 0

module _ {X : Set} (w : X → ℕ) (xs : List X) where
  Pr : (X → Bool) → ℕ
  Pr E = total (λ x → w x * [ E x ]) xs

  private
    point : ∀ v (g₀ g₁ b : Bool) → (b ≡ false → g₀ ≡ g₁) → v * [ g₀ ] ≤ v * [ g₁ ] + v * [ b ]
    point v g₀ g₁ true _ = NP.≤-trans (NP.*-monoʳ-≤ v (le g₀)) (NP.m≤n+m (v * 1) (v * [ g₁ ]))
      where
      le : ∀ g → [ g ] ≤ 1
      le true = NP.≤-refl
      le false = z≤n
    point v g₀ g₁ false same = NP.≤-trans (NP.≤-reflexive (cong (λ g → v * [ g ]) (same refl))) (NP.m≤m+n _ _)

  until-bad : ∀ (G₀ G₁ bad : X → Bool) → (∀ x → bad x ≡ false → G₀ x ≡ G₁ x) → Pr G₀ ≤ Pr G₁ + Pr bad
  until-bad G₀ G₁ bad same = NP.≤-trans (total-mono (λ x → point (w x) (G₀ x) (G₁ x) (bad x) (same x)) xs)
    (NP.≤-reflexive (total-+ (λ x → w x * [ G₁ x ]) (λ x → w x * [ bad x ]) xs))

  -- A chain of hops G₀ → G₁ → … → G_k with bad events between them.
  data Hops : (X → Bool) → (X → Bool) → ℕ → Set where
    stop : ∀ {G} → Hops G G 0
    hop  : ∀ {G G′ H loss} (bad : X → Bool) → (∀ x → bad x ≡ false → G x ≡ G′ x) → Hops G′ H loss → Hops G H (Pr bad + loss)

  hops : ∀ {G H loss} → Hops G H loss → Pr G ≤ Pr H + loss
  hops stop = NP.m≤m+n _ 0
  hops (hop {G′ = G′} {H} {loss} bad same rest) = NP.≤-trans (until-bad _ G′ bad same)
    (NP.≤-trans (NP.+-monoˡ-≤ (Pr bad) (hops rest)) (NP.≤-reflexive (re (Pr H) loss (Pr bad))))
    where
    re : ∀ h l b → h + l + b ≡ h + (b + l)
    re = solve-∀

-- Coins {0, 1, 2, 3}: G₀ = [x < 2], G₁ = [x < 1] differ only at x = 1;
-- with bad = [x = 1]: 2 ≤ 1 + 1.
private
  open import Data.Nat.Base using (_<ᵇ_; _≡ᵇ_)
  open import Data.List.Base using (upTo)
  example : Pr (λ _ → 1) (upTo 4) (λ x → x <ᵇ 2) ≡ 2
  example = refl
  example-bound : Pr (λ _ → 1) (upTo 4) (λ x → x <ᵇ 2) ≤ Pr (λ _ → 1) (upTo 4) (λ x → x <ᵇ 1) + Pr (λ _ → 1) (upTo 4) (λ x → x ≡ᵇ 1)
  example-bound = until-bad (λ _ → 1) (upTo 4) _ _ _ same
    where
    same : ∀ x → (x ≡ᵇ 1) ≡ false → (x <ᵇ 2) ≡ (x <ᵇ 1)
    same zero e = refl
    same (suc zero) ()
    same (suc (suc x)) e = refl

-- Union bound over opportunities: if success implies that some
-- opportunity event Eᵢ occurs, then Pr[success] ≤ Σᵢ Pr[Eᵢ]
-- (`union-bound`), and Pr[success] ≤ total weight (`trivial-bound`);
-- together Pr ≤ min(W, Σᵢ αᵢ) whenever Pr[Eᵢ] ≤ αᵢ. PQSB's
-- `Strategy.search_bound` (Q + 1)α is the case of Q + 1 opportunities each
-- with αᵢ = α; `RandomOracle.search-bound` proves the per-opportunity bound
-- for fresh oracle answers.
module _ {X : Set} (w : X → ℕ) (xs : List X) where
  open import Data.Bool.Base using (_∨_)

  any-of : List (X → Bool) → X → Bool
  any-of [] x = false
  any-of (E ∷ Es) x = E x ∨ any-of Es x

  sum-Pr : List (X → Bool) → ℕ
  sum-Pr [] = 0
  sum-Pr (E ∷ Es) = Pr w xs E + sum-Pr Es

  private
    or-le : ∀ v (a b : Bool) → v * [ a Data.Bool.Base.∨ b ] ≤ v * [ a ] + v * [ b ]
    or-le v true b = NP.m≤m+n (v * 1) (v * [ b ])
    or-le v false b = NP.≤-reflexive (sym (cong (_+ v * [ b ]) (NP.*-zeroʳ v)))
    import Data.Bool.Base

  union-bound : ∀ Es (S : X → Bool) → (∀ x → S x ≡ true → any-of Es x ≡ true) → Pr w xs S ≤ sum-Pr Es
  union-bound Es S imp = NP.≤-trans (total-mono (λ x → mono x (S x) refl) xs) (go Es)
    where
    mono : ∀ x b → S x ≡ b → w x * [ b ] ≤ w x * [ any-of Es x ]
    mono x true e = NP.≤-reflexive (cong (λ c → w x * [ c ]) (sym (imp x e)))
    mono x false e = NP.≤-trans (NP.≤-reflexive (NP.*-zeroʳ (w x))) z≤n
    go : ∀ Es → total (λ x → w x * [ any-of Es x ]) xs ≤ sum-Pr Es
    go [] = NP.≤-reflexive (trans (total-cong (λ x → NP.*-zeroʳ (w x)) xs) (Probability.Finite.total-zero xs))
      where import Probability.Finite
    go (E ∷ Es) = NP.≤-trans (total-mono (λ x → or-le (w x) (E x) (any-of Es x)) xs)
      (NP.≤-trans (NP.≤-reflexive (total-+ (λ x → w x * [ E x ]) (λ x → w x * [ any-of Es x ]) xs))
                  (NP.+-monoʳ-≤ (Pr w xs E) (go Es)))

  trivial-bound : ∀ (S : X → Bool) → Pr w xs S ≤ total w xs
  trivial-bound S = total-mono (λ x → le (w x) (S x)) xs
    where
    le : ∀ v b → v * [ b ] ≤ v
    le v true = NP.≤-reflexive (NP.*-identityʳ v)
    le v false = NP.≤-trans (NP.≤-reflexive (NP.*-zeroʳ v)) z≤n
