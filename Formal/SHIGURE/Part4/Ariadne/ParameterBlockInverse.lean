import Formal.SHIGURE.Part4.Ariadne.ParameterBlockRecover

/-! # Strict inverse comparisons for the affine input of Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

open Symbolic CategoryTheory
universe l
variable (D : Layout K) [FiniteDimensional k A] (fin : K.IsFinite)
  {J : Type l} (U : J → Closed K) (O : J → Set (Edge V))
  (p : locus M d K c D.P)
  (outside : ∀ i j, j ≠ i → (U j).edges ⊆ O i)
  (cover : Closed.Covers U)
  (S : Set D.Candidate)

/-- Decoding after encoding recovers every repair and its full automorphism group. -/
theorem store_restore :
    storeRepair L M d K c D fin U O p outside S ⋙
      restoreRepair L M d K c D fin U O p outside cover S = 𝟭 _ :=
  encode_decode (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside cover S

/-- All internal choices in the symbolic family survive restoration. -/
theorem restore_store :
    restoreRepair L M d K c D fin U O p outside cover S ⋙
      storeRepair L M d K c D fin U O p outside S = 𝟭 _ :=
  decode_encode (plans L M d K c D fin U O p) p.val (scalar L (ref M d p.val))
    (realize_laws L M d K c D.P p).2 (plans_eq L M d K c D fin U O p) outside cover S

end SHIGURE.Ariadne.AffineFamily
