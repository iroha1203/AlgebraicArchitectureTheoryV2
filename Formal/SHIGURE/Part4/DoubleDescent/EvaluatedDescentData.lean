import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionNatural

/-! # Two-fiber descent of evaluated records in Theorem 10.8

## Implementation notes

Use the actual transport of Construction 8.8, allowing arbitrary categories
here so that both discrete values and groupoids with automorphisms are
covered. The first leg evaluates the marked record. The second leg
includes the allowed values. Reconstruct both objects with the prescribed
local identifications, and use full faithfulness in the value category
only to recover the comparison between them.
-/

noncomputable section
namespace SHIGURE.EvaluatedDescent
open CategoryTheory CategoryTheory.Limits ConstrainedChanges Reconstruction
universe u v w t i j k l m n p q
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {V : Type m} [Category.{n} V] {W : Type p} [Category.{q} W]
  {F : C ⥤ M} {G : D ⥤ N} {I : V ⥤ M} {J : W ⥤ N}
  {R : C ⥤ D} {S : M ⥤ N} {T : V ⥤ W}
  (e : R ⋙ G ≅ F ⋙ S) (d : T ⋙ J ≅ I ⋙ S)

/-- The actual restriction of a record with an allowed value and a comparison. -/
abbrev restrict := pullbackMap R S T e d

variable (X : CategoricalPullback G J) (L : Lift R X.fst) (H : Lift T X.snd)

/-- The local comparison transported to the restrictions of the two reconstructions. -/
def transported : S.obj (F.obj L.obj) ≅ S.obj (I.obj H.obj) :=
  (e.app L.obj).symm ≪≫ G.mapIso L.localIso ≪≫ X.iso ≪≫
    (J.mapIso H.localIso).symm ≪≫ d.app H.obj

/-- The identified local comparison, on the forward arrow. -/
theorem transported_hom :
    (transported e d X L H).hom = e.inv.app L.obj ≫ G.map L.localIso.hom ≫
      X.iso.hom ≫ J.map H.localIso.inv ≫ d.hom.app H.obj := rfl

/-- The lifted comparison retains the full evaluation isomorphism. -/
def assemble [S.Full] [S.Faithful] : CategoricalPullback F I :=
  ⟨L.obj, H.obj, S.preimageIso (transported e d X L H)⟩

/-- Restriction of the recovered identification. -/
theorem assemble_formula [S.Full] [S.Faithful] :
    S.map (assemble e d X L H).iso.hom = (transported e d X L H).hom :=
  S.map_preimage _

end SHIGURE.EvaluatedDescent
