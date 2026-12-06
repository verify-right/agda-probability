{-# OPTIONS --safe --without-K #-}
-- Lazy and eager random oracles agree pointwise.
--
-- An eager oracle fixes a whole table H : X → Y before the adversary runs.
-- A lazy oracle keeps a list K of answered queries; it answers repeated
-- queries from K and fresh ones from H, recording them. If K agrees with
-- H (`Consistent`), both runs of any adaptive strategy return the same
-- output (`lazy≡eager`). Averaging over uniform tables H therefore gives
-- equal output laws: sampling fresh answers on demand is the same
-- experiment as sampling the table up front. Reference: Bellare and
-- Rogaway, EUROCRYPT 2006 (lazy sampling in game-playing proofs).
-- `RandomOracle.fresh-hits` counts the lazy experiment; this lemma lets
-- it be read as the eager one.
open import Relation.Binary.Definitions using (DecidableEquality)
module Probability.LazySampling {X Y : Set} (_≟_ : DecidableEquality X) where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

data Strategy : Set where
  done  : X → Strategy
  query : X → (Y → Strategy) → Strategy

lookup : List (X × Y) → X → Maybe Y
lookup [] x = nothing
lookup ((x′ , y) ∷ K) x with x′ ≟ x
... | yes _ = just y
... | no _ = lookup K x

eager : (X → Y) → Strategy → X
eager H (done x) = x
eager H (query x k) = eager H (k (H x))

lazy : (X → Y) → List (X × Y) → Strategy → X
lazy H K (done x) = x
lazy H K (query x k) with lookup K x
... | just y = lazy H K (k y)
... | nothing = lazy H ((x , H x) ∷ K) (k (H x))

Consistent : (X → Y) → List (X × Y) → Set
Consistent H K = ∀ x {y} → lookup K x ≡ just y → H x ≡ y

private
  extend : ∀ H K x → Consistent H K → Consistent H ((x , H x) ∷ K)
  extend H K x c x′ e with x ≟ x′
  extend H K x c x′ refl | yes refl = refl
  ... | no _ = c x′ e

lazy≡eager : ∀ H K → Consistent H K → ∀ s → lazy H K s ≡ eager H s
lazy≡eager H K c (done x) = refl
lazy≡eager H K c (query x k) with lookup K x in e
... | just y = trans (lazy≡eager H K c (k y)) (cong (λ z → eager H (k z)) (sym (c x e)))
... | nothing = lazy≡eager H ((x , H x) ∷ K) (extend H K x c) (k (H x))

-- The empty list is consistent with every table.
lazy≡eager₀ : ∀ H s → lazy H [] s ≡ eager H s
lazy≡eager₀ H = lazy≡eager H [] (λ x ())

