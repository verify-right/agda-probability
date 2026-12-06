{-# OPTIONS --safe --without-K #-}
-- Finite hypergraph core representatives by support-union equality.
module Probability.HypergraphCores where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _^_; _*_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; not; _∧_; _∨_)
import Data.Bool.Properties as B
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_; map; length)
import Data.List.Properties as ListProperties
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllProperties
open import Data.Vec.Base using (Vec; tabulate; lookup)
import Data.Vec.Properties as V
open import Relation.Binary.Bundles using (DecSetoid)
import Data.List.Relation.Unary.Unique.DecSetoid.Properties as UniqueDec
import Data.List.Relation.Unary.Unique.Setoid as Unique
import Data.List.Relation.Unary.Unique.Setoid.Properties as UniqueProperties
import Relation.Binary.PropositionalEquality as Equality
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; tail; weight)
import Probability.JointInclusion as J
import Probability.SeedMoment as S
import Data.List.Membership.Propositional
import Probability.Finite as F
import Probability.FiniteCardinality as FC

module Core {E : Set} (n : ℕ) (outcomes : List (Vector n)) (edges : List E)
  (μ : Vector n → ℕ) (a : E → ℕ) (Vtx : E → Vector n) where

  module M = S outcomes edges μ a (λ e v → J.sub (Vtx e) v)

  support : List E → Vec Bool n
  support t = tabulate (J.⋃ (map Vtx t))

  _≈_ : List E → List E → Set
  t ≈ u = support t ≡ support u

  _≈?_ : (t u : List E) → Dec (t ≈ u)
  t ≈? u = V.≡-dec B._≟_ (support t) (support u)

  support-setoid : DecSetoid _ _
  support-setoid = record
    { Carrier = List E
    ; _≈_ = _≈_
    ; isDecEquivalence = record
      { isEquivalence = record { refl = refl ; sym = sym ; trans = trans }
      ; _≟_ = _≈?_
      }
    }

  sub-cong : ∀ {m} (T U v : Vector m) → (∀ i → T i ≡ U i) → J.sub T v ≡ J.sub U v
  sub-cong {zero} T U v eq = refl
  sub-cong {suc m} T U v eq = cong₂ _∧_
    (cong (λ b → not b ∨ v zero) (eq zero))
    (sub-cong (tail T) (tail U) (tail v) (λ i → eq (suc i)))

  support-point : ∀ t u → t ≈ u → ∀ i → J.⋃ (map Vtx t) i ≡ J.⋃ (map Vtx u) i
  support-point t u eq i = trans (sym (V.lookup∘tabulate (J.⋃ (map Vtx t)) i))
    (trans (cong (λ x → lookup x i) eq) (V.lookup∘tabulate (J.⋃ (map Vtx u)) i))

  in-union : ∀ t v → M.In t v ≡ J.sub (J.⋃ (map Vtx t)) v
  in-union [] v = sym (J.sub-∅ v)
  in-union (e ∷ t) v = trans (cong (J.sub (Vtx e) v ∧_) (in-union t v))
    (sym (J.sub-∨ (Vtx e) (J.⋃ (map Vtx t)) v))

  support-sound : ∀ t u → t ≈ u → ∀ v → M.In t v ≡ M.In u v
  support-sound t u eq v = trans (in-union t v)
    (trans (sub-cong _ _ v (support-point t u eq)) (sym (in-union u v)))

  empty-weight : ∀ m → weight (J.∅ {m}) ≡ 0
  empty-weight zero = refl
  empty-weight (suc m) = empty-weight m

  -- A tuple of k edges of size at most d has a union of size at most k·d.
  union-weight-bound : ∀ d t → All (λ e → weight (Vtx e) ≤ d) t →
    weight (J.⋃ (map Vtx t)) ≤ length t * d
  union-weight-bound d [] All.[] = N.≤-reflexive (empty-weight n)
  union-weight-bound d (e ∷ t) (head All.∷ rest) = N.≤-trans
    (J.weight-union-bound (Vtx e) (J.⋃ (map Vtx t)))
    (N.+-mono-≤ head (union-weight-bound d t rest))

  module Bound (listed : ∀ e → e Data.List.Membership.Propositional.∈ edges) (L b : ℕ) where
    module EB = M.EnumeratedCores listed L b
    module Representatives = EB.DeduplicatedBy _≈_ _≈?_ support-sound
    -- Retained tuples have pairwise distinct support unions.
    distinct-supports : Unique.Unique (DecSetoid.setoid support-setoid) Representatives.representatives
    distinct-supports = UniqueDec.deduplicate-! support-setoid (EB.cores L)
    support-vectors-distinct : Unique.Unique (Equality.setoid (Vec Bool n)) (map support Representatives.representatives)
    support-vectors-distinct = UniqueProperties.map⁺ (DecSetoid.setoid support-setoid)
      (Equality.setoid (Vec Bool n)) (λ eq → eq) distinct-supports
    -- A property of every representative bounds their number by the
    -- number of matching vectors in the finite support universe.
    support-filter-count : ∀ (p : Vec Bool n → Bool) →
      All (λ t → p (support t) ≡ true) Representatives.representatives →
      length Representatives.representatives ≤
        Probability.FixedWeight.count p (F.Finite.elements (F.vectors≡ F.bool n))
    support-filter-count p all-p = N.≤-trans
      (N.≤-reflexive (sym (ListProperties.length-map support Representatives.representatives)))
      (FC.Bound.unique-filter-size (Equality.setoid (Vec Bool n)) (F.vectors≡ F.bool n) p
        (λ eq → cong p eq) (map support Representatives.representatives) support-vectors-distinct
        (AllProperties.map⁺ all-p))

    -- Each retained union is a different Boolean vector of length n.
    support-count : length Representatives.representatives ≤ 2 ^ n
    support-count = N.≤-trans
      (N.≤-reflexive (sym (ListProperties.length-map support Representatives.representatives)))
      (N.≤-trans (FC.Bound.unique-size (Equality.setoid (Vec Bool n)) (F.vectors≡ F.bool n)
        (map support Representatives.representatives) support-vectors-distinct)
        (N.≤-reflexive (F.vectors-size F.bool n)))
    tail-bound = EB.deduplicated-by-tail-bound _≈_ _≈?_ support-sound

module Example where
  open import Data.Bool.Base using (true; false)
  open import Data.List.Relation.Unary.Any using (here; there)
  open import Data.List.Base using (length)
  all-edges : List Bool
  all-edges = false ∷ true ∷ []
  listed : ∀ e → e Data.List.Membership.Propositional.∈ all-edges
  listed false = here refl
  listed true = there (here refl)
  edge : Bool → Vector 1
  edge _ _ = true
  module H = Core 1 [] all-edges (λ _ → 1) (λ _ → 1) edge
  module C = H.Bound listed 1 1
  two-distinct-supports : length C.Representatives.representatives ≡ 2
  two-distinct-supports = refl
