{-# OPTIONS --safe --without-K #-}
-- Finite spaces of functions, with pointwise setoid equality.
-- Tabulation and lookup transport a finite vector enumeration to functions;
-- `functions-size` counts them without assuming function extensionality.
-- Direct migration from SmallWood.MaskSpace.
module Probability.FiniteFunction where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (lookup; tabulate)
import Data.Vec.Properties as VecP
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Data.List.Base using (length)
import Data.List.Properties as ListP
open import Relation.Nullary.Decidable using (Dec; map′)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Finite using (Finite; transport; vectors; vectors-size)
open import Relation.Binary.Bundles using (Setoid)

-- Functions Fin k → S, compared pointwise, are finite when S is.
module _ {ℓ} {S : Setoid 0ℓ ℓ} (FS : Finite S) where
  private module S = Setoid S

  pointwise : ℕ → Setoid 0ℓ ℓ
  pointwise k = record
    { Carrier = Fin k → S.Carrier
    ; _≈_ = λ f g → ∀ j → f j S.≈ g j
    ; isEquivalence = record { refl = λ j → S.refl ; sym = λ e j → S.sym (e j) ; trans = λ e e′ j → S.trans (e j) (e′ j) } }

  functions : ∀ k → Finite (pointwise k)
  functions k = transport (vectors FS k) decide lookup tabulate to from
    where
    decide : ∀ m m′ → Dec (∀ j → m j S.≈ m′ j)
    decide m m′ = map′ PW.tabulate⁻ PW.tabulate⁺ (PW.decidable (Finite._≟_ FS) (tabulate m) (tabulate m′))

    to : ∀ {v m} → (∀ j → m j S.≈ lookup v j) → PW.Pointwise S._≈_ (tabulate m) v
    to {v} e = P.subst (PW.Pointwise S._≈_ _) (VecP.tabulate∘lookup v) (PW.tabulate⁺ e)

    from : ∀ {v m} → PW.Pointwise S._≈_ (tabulate m) v → ∀ j → m j S.≈ lookup v j
    from {v} e = PW.tabulate⁻ (P.subst (PW.Pointwise S._≈_ _) (P.sym (VecP.tabulate∘lookup v)) e)

  functions-size : ∀ k → Finite.size (functions k) ≡ Finite.size FS ^ k
  functions-size k = P.trans (ListP.length-map lookup (Finite.elements (vectors FS k))) (vectors-size FS k)

