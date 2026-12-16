import Formal.SHIGURE.Part4.Ariadne.BinaryStrict
import Formal.SHIGURE.Part4.Ariadne.BinaryFull
import Formal.SHIGURE.Part4.Ariadne.BinaryPair

/-! # The repair equivalence of Theorem 11.6

The displayed isomorphism goes from the original object of the
pullback to the pair of restrictions. Its left component is the
chosen move, followed by transport along the equality from gluing.
-/

noncomputable section
namespace SHIGURE.Ariadne.Binary
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- The two comparisons intertwine the specified overlap isomorphism. -/
def comparison (T : Overlap H L.P U W) (D : Repair H L Set.univ)
    (hu : LocalRepair.ofGlobal D U = moved T.fst (shift T))
    (hw : LocalRepair.ofGlobal D W = T.snd) :
    T ≅ parts D U W :=
  CategoricalPullback.mkIso (asIso (moveHom T.fst (shift T)) ≪≫ eqToIso hu.symm)
    (eqToIso hw.symm) (by
      apply LocalReident.ext
      intro x
      rw [LocalReident.comp_app, LocalReident.comp_app, parts_app, one_mul]
      change (moveHom T.fst (shift T) ≫ eqToHom hu.symm).app ⟨x.val, x.property.1⟩ =
        (LocalReident.app (eqToHom hw.symm) ⟨x.val, x.property.2⟩) * T.iso.hom.app x
      rw [LocalReident.comp_app, LocalReident.eqToHom_app, LocalReident.eqToHom_app,
        one_mul, one_mul, shift_app])

variable (H : Frame K R) (L : Layout K) (U W : Closed K)
  (c : Closed.Covers (Mayer.pieces U W))

include c in
/-- Essential surjectivity uses the zero extension on vertices only. -/
theorem split_essSurj : (Binary.split H L U W).EssSurj where
  mem_essImage T := by
    obtain ⟨D, ⟨hu, hw⟩, _⟩ := glue_pair L U W c _ _ (strict T)
    exact ⟨D, ⟨(comparison T D hu hw).symm⟩⟩

/-- The homotopy pullback equivalence of (11.6), via the actual restriction functor. -/
def equivalence (h : Closed.Covers (Mayer.pieces U W)) :
    Repair H L Set.univ ≌ Overlap H L.P U W := by
  letI : (Binary.split H L U W).IsEquivalence := {
    full := split_full H L U W h
    faithful := split_faithful H L U W h
    essSurj := split_essSurj H L U W h }
  exact (Binary.split H L U W).asEquivalence

end SHIGURE.Ariadne.Binary
