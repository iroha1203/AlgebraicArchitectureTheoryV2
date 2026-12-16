import Formal.SHIGURE.Part4.Ariadne.PatchComposition
import Formal.SHIGURE.Part4.Ariadne.MayerData
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # The restriction functor to the homotopy pullback in (11.6)

## Implementation notes

Use the same categorical pullback as in Chapter 8. An arbitrary
object chooses the overlap comparison. For the restriction of a
global repair it is induced by equality of the two restrictions.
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

/-- The groupoid of pairs together with an isomorphism over their overlap. -/
abbrev Overlap (H : Frame K R) (P U W : Closed K) :=
  CategoricalPullback (Patch.restrict H P (U.inter_left W))
    (Patch.restrict H P (U.inter_right W))

/-- Strict compatibility for restrictions of global repairs. -/
theorem agree (A : Repair H L Set.univ) (U W : Closed K) :
    (LocalRepair.ofGlobal A U).restrict (U.inter_left W) =
      (LocalRepair.ofGlobal A W).restrict (U.inter_right W) :=
  (LocalRepair.restrict_ofGlobal A _).trans (LocalRepair.restrict_ofGlobal A _).symm

/-- The global object with its canonical comparison. -/
def parts (A : Repair H L Set.univ) (U W : Closed K) : Overlap H L.P U W :=
  ⟨LocalRepair.ofGlobal A U, LocalRepair.ofGlobal A W, eqToIso (agree A U W)⟩

/-- Canonical overlap comparisons are trivial at every vertex. -/
theorem parts_app (A : Repair H L Set.univ) (U W : Closed K) (x : (U.inter W).vertices) :
    (parts A U W).iso.hom.app x = 1 :=
  LocalReident.eqToHom_app (agree A U W) x

/-- Restriction of both objects and all comparisons, before assuming a cover. -/
def split (H : Frame K R) (L : Layout K) (U W : Closed K) :
    Repair H L Set.univ ⥤ Overlap H L.P U W where
  obj A := parts A U W
  map {A B} f := {
    fst := Patch.projectHom U f
    snd := Patch.projectHom W f
    w := by
      apply LocalReident.ext
      intro x
      rw [LocalReident.comp_app, LocalReident.comp_app, parts_app, parts_app, one_mul, mul_one]
      rfl }
  map_id _ := CategoricalPullback.hom_ext rfl rfl
  map_comp _ _ := CategoricalPullback.hom_ext rfl rfl

end SHIGURE.Ariadne.Binary
