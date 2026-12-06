{-# OPTIONS --safe --without-K #-}
-- Adaptive search against a lazily sampled random function.
--
-- A strategy (`Strategy`) is a finite decision tree: it either outputs a
-- label x, or queries a label x and continues according to the answer.
-- Answers are drawn lazily: the first query of a label draws a fresh
-- answer uniformly from the list ys of possible answers; a repeated query
-- returns the stored answer. A label x is accepting under answer y when
-- T x y holds, and every label has at most a accepting answers
-- (count (T x) ys ≤ a).
--
-- Runs are counted over tapes in ys^(e+1): each fresh evaluation reads one
-- symbol, unread symbols are free. `fresh-hits (suc e) K s` is the number
-- of tapes on which some fresh queried label, or the output label if it is
-- fresh, is accepting, starting from the known answers K. Then
-- (`search-bound`)
--   fresh-hits (suc e) K s ≤ (depth s + 1) · a · |ys|^e   when depth s ≤ e,
-- i.e. probability at most (Q + 1)·a/|ys| for a strategy with at most Q
-- queries: the union bound over Q queried labels and the output label.
-- Labels already in K are excluded: their acceptance is decided by K.
--
-- This is the lazy-sampling form of `PQSB.Strategy.card_hitsNew_le` and
-- `search_bound` (PQSB, pqsb-lean/PQSB/Search.lean), which count functions
-- H : X → Y consistent with K. Here no function space is enumerated and no
-- classical reasoning is used; equality of labels is decided by `_≟_`.
-- The model is the classical random oracle; it says nothing about
-- quantum queries.
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ)
module Probability.RandomOracle {X Y : Set} (_≟_ : DecidableEquality X) (ys : List Y)
  (T : X → Y → Bool) (a : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _^_; _≤_; _⊔_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (count)

data Strategy : Set where
  done  : X → Strategy
  query : X → (Y → Strategy) → Strategy

size : ℕ
size = length ys

-- The largest number of queries along a path with answers in ys.
depth : Strategy → ℕ
depths : (Y → Strategy) → List Y → ℕ
depth (done x) = 0
depth (query x k) = suc (depths k ys)
depths k [] = 0
depths k (y ∷ zs) = depth (k y) ⊔ depths k zs

-- Known answers.
Known : Set
Known = List (X × Y)

lookup : Known → X → Maybe Y
lookup [] x = nothing
lookup ((x′ , y) ∷ K) x with x′ ≟ x
... | yes _ = just y
... | no _ = lookup K x

-- Tapes in ys^d on which some fresh label is accepting.
fresh-hits : ℕ → Known → Strategy → ℕ
fresh-list : ℕ → Known → X → (Y → Strategy) → List Y → ℕ
fresh-hits d K (done x) with lookup K x | d
... | just _  | _ = 0
... | nothing | zero = 0
... | nothing | suc e = count (T x) ys * size ^ e
fresh-hits d K (query x k) with lookup K x | d
... | just y  | _ = fresh-hits d K (k y)
... | nothing | zero = 0
... | nothing | suc e = fresh-list e K x k ys
fresh-list e K x k [] = 0
fresh-list e K x k (y ∷ zs) = (if T x y then size ^ e else fresh-hits e ((x , y) ∷ K) (k y)) + fresh-list e K x k zs

------------------------------------------------------------------------
-- Answers stay in ys.

data Valid : Known → Set where
  []  : Valid []
  _∷_ : ∀ {x y K} → y ∈ ys → Valid K → Valid ((x , y) ∷ K)

lookup-valid : ∀ {K} → Valid K → ∀ x {y} → lookup K x ≡ just y → y ∈ ys
lookup-valid [] x ()
lookup-valid (_∷_ {x′} m V) x e with x′ ≟ x
lookup-valid (_∷_ {x′} m V) x refl | yes _ = m
... | no _ = lookup-valid V x e

private
  depths-member : ∀ k {y} zs → y ∈ zs → depth (k y) ≤ depths k zs
  depths-member k (z ∷ zs) (here refl) = NP.m≤m⊔n (depth (k z)) (depths k zs)
  depths-member k (z ∷ zs) (there m) = NP.≤-trans (depths-member k zs m) (NP.m≤n⊔m (depth (k z)) (depths k zs))

  if-le : ∀ (b : Bool) (p q : ℕ) → (if b then p else q) ≤ (if b then p else 0) + q
  if-le true p q = NP.m≤m+n p q
  if-le false p q = NP.≤-refl

  -- count (T x) zs·P + |zs|·B bounds the list of branches.
  list-bound : ∀ e K x k B zs → (∀ {y} → y ∈ zs → fresh-hits e ((x , y) ∷ K) (k y) ≤ B) →
    (∀ y → (if T x y then size ^ e else 0) ≡ (if T x y then 1 else 0) * size ^ e) →
    fresh-list e K x k zs ≤ count (T x) zs * size ^ e + length zs * B
  list-bound e K x k B [] h t = z≤n
  list-bound e K x k B (y ∷ zs) h t =
    NP.≤-trans (NP.+-mono-≤ (NP.≤-trans (if-le (T x y) (size ^ e) _) (NP.+-mono-≤ (NP.≤-reflexive (t y)) (h (here refl))))
                            (list-bound e K x k B zs (λ m → h (there m)) t))
      (NP.≤-reflexive (re ((if T x y then 1 else 0)) (count (T x) zs) (size ^ e) B (length zs)))
    where
    re : ∀ c c′ p B l → c * p + B + (c′ * p + l * B) ≡ (c + c′) * p + (1 + l) * B
    re = solve-∀

  if-one : ∀ e (b : Bool) → (if b then size ^ e else 0) ≡ (if b then 1 else 0) * size ^ e
  if-one e true = sym (NP.*-identityˡ _)
  if-one e false = refl

-- The search bound.
search-bound : (∀ x → count (T x) ys ≤ a) →
  ∀ s K e → Valid K → depth s ≤ e → fresh-hits (suc e) K s ≤ (depth s + 1) * a * size ^ e
search-bound acc (done x) K e V le with lookup K x
... | just _ = z≤n
... | nothing = NP.≤-trans (NP.*-monoˡ-≤ (size ^ e) (acc x)) (NP.≤-reflexive (cong (_* size ^ e) (sym (NP.+-identityʳ a))))
search-bound acc (query x k) K zero V ()
search-bound acc (query x k) K (suc e) V (s≤s le) with lookup K x in eq
... | just y = NP.≤-trans (search-bound acc (k y) K (suc e) V (NP.≤-trans (depths-member k ys (lookup-valid V x eq)) (NP.m≤n⇒m≤1+n le)))
    (NP.*-monoˡ-≤ (size ^ suc e) (NP.*-monoˡ-≤ a (NP.+-monoˡ-≤ 1 (NP.≤-trans (depths-member k ys (lookup-valid V x eq)) (NP.n≤1+n _)))))
... | nothing =
  NP.≤-trans (list-bound (suc e) K x k B ys branch (λ y → if-one (suc e) (T x y)))
    (NP.≤-trans (NP.+-monoˡ-≤ (size * B) (NP.*-monoˡ-≤ (size ^ suc e) (acc x)))
      (NP.≤-reflexive (re a D size (size ^ e))))
  where
  D = depths k ys
  B = (D + 1) * a * size ^ e
  branch : ∀ {y} → y ∈ ys → fresh-hits (suc e) ((x , y) ∷ K) (k y) ≤ B
  branch {y} m = NP.≤-trans (search-bound acc (k y) ((x , y) ∷ K) e (m ∷ V) (NP.≤-trans (depths-member k ys m) le))
    (NP.*-monoˡ-≤ (size ^ e) (NP.*-monoˡ-≤ a (NP.+-monoˡ-≤ 1 (depths-member k ys m))))
  re : ∀ a D s p → a * (s * p) + s * ((D + 1) * a * p) ≡ (suc D + 1) * a * (s * p)
  re = solve-∀
