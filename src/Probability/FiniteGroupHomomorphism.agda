{-# OPTIONS --safe --without-K #-}
-- Fibres of a homomorphism of finite groups are translates of its kernel.
open import Level using (0ℓ)
open import Algebra.Bundles using (Group)
open import Probability.Finite using (Finite)
module Probability.FiniteGroupHomomorphism {ℓ ℓ′}
  (G : Group 0ℓ ℓ) (H : Group 0ℓ ℓ′)
  (FG : Finite (Group.setoid G)) (FH : Finite (Group.setoid H)) where

module G = Group G
module H = Group H
module FG = Finite FG
module FH = Finite FH
import Algebra.Properties.Group
module GP = Algebra.Properties.Group G
module HP = Algebra.Properties.Group H
import Data.Product.Base
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (count-total)
open import Probability.Finite using (module Map; same-does)

module Hom (f : G.Carrier → H.Carrier)
  (f-cong : ∀ {x y} → x G.≈ y → f x H.≈ f y)
  (hom : ∀ x y → f (x G.∙ y) H.≈ (f x H.∙ f y)) where

  module F = Map FG FH f

  private
    shift : G.Carrier → G.Carrier → G.Carrier
    shift a x = x G.∙ a

    shift-cong : ∀ a {x y} → x G.≈ y → shift a x G.≈ shift a y
    shift-cong a e = G.∙-cong e G.refl

    shift-injective : ∀ a {x y} → shift a x G.≈ shift a y → x G.≈ y
    shift-injective a {x} {y} e = GP.∙-cancelʳ a x y e

    module S (a : G.Carrier) = Map.Injective FG FG (shift a) (shift-cong a) (shift-injective a)

    indicator : H.Carrier → G.Carrier → ℕ
    indicator y x = if does (f x FH.≟ y) then 1 else 0

    respects : ∀ y → FG.Respects (indicator y)
    respects y {x} {x′} e = cong (λ z → if z then 1 else 0)
      (same-does (λ fx≈y → H.trans (H.sym (f-cong e)) fx≈y)
                 (λ fx′≈y → H.trans (f-cong e) fx′≈y)
                 (f x FH.≟ y) (f x′ FH.≟ y))

    shifted-event : ∀ a x → indicator (f a) (shift a x) ≡ indicator H.ε x
    shifted-event a x = cong (λ z → if z then 1 else 0)
      (same-does forward backward (f (shift a x) FH.≟ f a) (f x FH.≟ H.ε))
      where
      forward : f (shift a x) H.≈ f a → f x H.≈ H.ε
      forward h = HP.∙-cancelʳ (f a) (f x) H.ε
        (H.trans (H.sym (hom x a)) (H.trans h (H.sym (H.identityˡ (f a)))))
      backward : f x H.≈ H.ε → f (shift a x) H.≈ f a
      backward h = H.trans (hom x a) (H.trans (H.∙-cong h H.refl) (H.identityˡ (f a)))

  -- A fibre at any image point has the same size as the kernel fibre.
  fibre-image : ∀ a → F.fibre (f a) ≡ F.fibre H.ε
  fibre-image a =
    trans (count-total (λ x → does (f x FH.≟ f a)) FG.elements)
      (trans (sym (S.preserves a refl (indicator (f a)) (respects (f a))))
        (trans (FG.sum-cong (shifted-event a))
          (sym (count-total (λ x → does (f x FH.≟ H.ε)) FG.elements))))

  -- Surjectivity makes every fibre a kernel translate.
  fibre-surjective : (∀ y → Data.Product.Base.Σ G.Carrier (λ x → f x H.≈ y)) →
    ∀ y → F.fibre y ≡ F.fibre H.ε
  fibre-surjective onto y with onto y
  ... | x Data.Product.Base., e = trans (sym (F.fibre-respects e)) (fibre-image x)


  uniform-pushforward :
    (∀ y → Data.Product.Base.Σ G.Carrier (λ x → f x H.≈ y)) →
    ∀ g → FH.Respects g →
    FG.sum (λ x → g (f x)) ≡ F.fibre H.ε Data.Nat.Base.* FH.sum g
  uniform-pushforward onto g resp = F.uniform (F.fibre H.ε) (fibre-surjective onto) g resp
