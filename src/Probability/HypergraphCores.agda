{-# OPTIONS --safe --without-K #-}
-- Finite hypergraph core representatives by support-union equality.
module Probability.HypergraphCores where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _≤ᵇ_; _^_; _*_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_)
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
open import Probability.FixedWeight using (Vector; tail; weight; weight-cong)
import Probability.JointInclusion as J
import Probability.SeedMoment as S
import Data.List.Membership.Propositional
import Probability.Finite as F
import Probability.FiniteCardinality as FC
import Probability.WeightShells as Shells
open import Probability.FixedWeight using (total; total-cong)
open import Probability.ListTotals using (total-scale)
open import Probability.Finite using (total-mono; total-one)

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

    -- If all edges have size at most d, retained supports have size ≤ L·d.
    support-bounded-count : ∀ d → (∀ e → weight (Vtx e) ≤ d) →
      length Representatives.representatives ≤
        Probability.FixedWeight.count (λ v → weight (lookup v) ≤ᵇ (L * d))
          (F.Finite.elements (F.vectors≡ F.bool n))
    support-bounded-count d edge-bound = support-filter-count
      (λ v → weight (lookup v) ≤ᵇ (L * d))
      (All.map {P = λ t → length t ≤ L}
        {Q = λ t → (weight (lookup (support t)) ≤ᵇ (L * d)) ≡ true}
        (λ {t} → bounded {t}) retained-lengths)
      where
      retained-lengths : All (λ t → length t ≤ L) Representatives.representatives
      retained-lengths = AllProperties.deduplicate⁺ _≈?_ (EB.cores-length L)
      edges-bounded : ∀ t → All (λ e → weight (Vtx e) ≤ d) t
      edges-bounded [] = All.[]
      edges-bounded (e ∷ t) = edge-bound e All.∷ edges-bounded t
      truth : ∀ {b} → Data.Bool.Base.T b → b ≡ true
      truth {true} _ = refl
      truth {false} ()
      bounded : ∀ {t} → length t ≤ L → (weight (lookup (support t)) ≤ᵇ (L * d)) ≡ true
      bounded {t} len = truth (N.≤⇒≤ᵇ (N.≤-trans
        (N.≤-reflexive (weight-cong (V.lookup∘tabulate (J.⋃ (map Vtx t)))))
        (N.≤-trans (union-weight-bound d t (edges-bounded t)) (N.*-monoˡ-≤ d len))))

    -- Count the bounded supports by their exact Hamming-weight shells.
    support-binomial-bound : ∀ d → (∀ e → weight (Vtx e) ≤ d) →
      length Representatives.representatives ≤ Probability.FixedWeight.upto (Probability.FixedWeight.choose n) (L * d)
    support-binomial-bound d edge-bound = N.≤-trans (support-bounded-count d edge-bound)
      (N.≤-reflexive (Shells.vector-bounded-count n (L * d)))

    -- Each retained union is a different Boolean vector of length n.
    support-count : length Representatives.representatives ≤ 2 ^ n
    support-count = N.≤-trans
      (N.≤-reflexive (sym (ListProperties.length-map support Representatives.representatives)))
      (N.≤-trans (FC.Bound.unique-size (Equality.setoid (Vec Bool n)) (F.vectors≡ F.bool n)
        (map support Representatives.representatives) support-vectors-distinct)
        (N.≤-reflexive (F.vectors-size F.bool n)))
    tail-bound = EB.deduplicated-by-tail-bound _≈_ _≈?_ support-sound

    -- Each bad-core mass is bounded by c; sum only over distinct unions.
    bad-sum-bound : ∀ d c → (∀ e → weight (Vtx e) ≤ d) →
      (∀ t → M.mass (λ v → M.bit (EB.bad t v)) ≤ c) →
      total (λ t → M.mass (λ v → M.bit (EB.bad t v))) Representatives.representatives ≤
        Probability.FixedWeight.upto (Probability.FixedWeight.choose n) (L * d) * c
    bad-sum-bound d c edge-bound mass-bound = N.≤-trans (total-mono mass-bound reps)
      (N.≤-trans (N.≤-reflexive (trans (total-cong (λ _ → sym (N.*-identityʳ c)) reps)
        (trans (total-scale c (λ _ → 1) reps)
          (trans (cong (c *_) (total-one reps)) (N.*-comm c (length reps))))))
        (N.*-monoˡ-≤ c (support-binomial-bound d edge-bound)))
      where reps = Representatives.representatives

    binomial-tail-bound : ∀ d c → (∀ e → weight (Vtx e) ≤ d) →
      (∀ t → M.mass (λ v → M.bit (EB.bad t v)) ≤ c) → ∀ T →
      T ^ L * M.mass (λ v → M.bit (T ≤ᵇ M.X v)) ≤
        T ^ L * (Probability.FixedWeight.upto (Probability.FixedWeight.choose n) (L * d) * c) +
          b ^ L * M.mass (λ _ → 1)
    binomial-tail-bound d c edge-bound mass-bound T = N.≤-trans (tail-bound T)
      (N.+-monoˡ-≤ (b ^ L * M.mass (λ _ → 1))
        (N.*-monoʳ-≤ (T ^ L) (bad-sum-bound d c edge-bound mass-bound)))

    -- One more moment uses the same family of cores of length at most L.
    short-binomial-tail-bound : ∀ d c → (∀ e → weight (Vtx e) ≤ d) →
      (∀ t → M.mass (λ v → M.bit (EB.bad t v)) ≤ c) → ∀ T →
      T ^ suc L * M.mass (λ v → M.bit (T ≤ᵇ M.X v)) ≤
        T ^ suc L * (Probability.FixedWeight.upto (Probability.FixedWeight.choose n) (L * d) * c) +
          b ^ suc L * M.mass (λ _ → 1)
    short-binomial-tail-bound d c edge-bound mass-bound T = N.≤-trans
      (EB.short-representative-tail-bound Representatives.representatives
        (EB.event-cover Representatives.representatives Representatives.select) T)
      (N.+-monoˡ-≤ (b ^ suc L * M.mass (λ _ → 1))
        (N.*-monoʳ-≤ (T ^ suc L) (bad-sum-bound d c edge-bound mass-bound)))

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
  bounded-example : length C.Representatives.representatives ≤ 2
  bounded-example = C.support-bounded-count 1 (λ _ → N.≤-refl)
  binomial-example : length C.Representatives.representatives ≤ 2
  binomial-example = C.support-binomial-bound 1 (λ _ → N.≤-refl)
