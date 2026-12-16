import Formal.SHIGURE.Part4.Ariadne.FaithData

/-! # Detecting equation (8.2) at the fixed objects in Proposition 11.5a

## Implementation notes

Only the comparison is tested on the discrete subcategory. Both input
completions already carry the full identification natural in every
fixed arrow. In particular no extension of arbitrary vertex data is assumed.
-/

noncomputable section
namespace SHIGURE.Ariadne.FixedShape
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits ConstrainedChanges
universe i j k l m n
variable {I : Type i} [Category.{j} I] {J : Type k} [Category.{l} J]
  {E : Type m} [Category.{n} E] (F : I ⥤ J) (d : I ⥤ E)

/-- Read the same ambient diagram and the fixed identification at every retained point. -/
def atPoints (A : DiagramCompletion F d) : DiagramCompletion (points F) (points d) :=
  diagramCompletionObj _ _ A.fst.of (Discrete.natIso
    (fun x => (fixedIdentification F d A).app x.as))

/-- For any ambient comparison the entire equation (8.2) can be checked at the points. -/
theorem points_iff {A B : DiagramCompletion F d} (g : A.fst.of ≅ B.fst.of) :
    isoWhiskerLeft F g ≪≫ fixedIdentification F d B = fixedIdentification F d A ↔
      isoWhiskerLeft (points F) g ≪≫ fixedIdentification _ _ (atPoints F d B) =
        fixedIdentification _ _ (atPoints F d A) := by
  constructor
  · intro h
    apply Iso.ext
    apply NatTrans.ext
    funext x
    exact NatTrans.congr_app (congrArg Iso.hom h) x.as
  · intro h
    apply Iso.ext
    apply NatTrans.ext
    funext x
    exact NatTrans.congr_app (congrArg Iso.hom h) (Discrete.mk x)

/-- Restrict the identification, preserving the whole ambient isomorphism. -/
def pointsFunctor : DiagramCompletion F d ⥤ DiagramCompletion (points F) (points d) where
  obj := atPoints F d
  map {A B} f := endpointFiberHom _ _ f.fst (Core.hom_ext
    (congrArg Iso.hom ((points_iff F d (A := A) (B := B) f.fst.iso).mp
      (diagramCompletion_comparison F d f))))
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- Recover every comparison between the images of two records. -/
def pointsHomEquiv (A B : DiagramCompletion F d) :
    (A ⟶ B) ≃ (atPoints F d A ⟶ atPoints F d B) where
  toFun := (pointsFunctor F d).map
  invFun f := endpointFiberHom _ _ f.fst (Core.hom_ext
    (congrArg Iso.hom ((points_iff F d (A := A) (B := B) f.fst.iso).mpr
      (diagramCompletion_comparison _ _ f))))
  left_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

end SHIGURE.Ariadne.FixedShape
