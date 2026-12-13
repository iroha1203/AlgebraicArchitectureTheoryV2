import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextRawRows
import Mathlib.CategoryTheory.Whiskering

/-! # Evaluation coherence for supported fixed Set contexts

The strict fixed and raw diagrams give each evaluation square as an
equality of functors. The unit and composition pasting laws for the
resulting natural isomorphisms are proved componentwise below.
The existing pairwise raw restriction and its evaluation iso are the
corresponding maps in these diagrams.
-/

universe u v j h

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory Opposite

namespace StrictCatNaturality

variable {J : Type j} [Category.{h} J] {F G : J ⥤ Cat.{v,u}} (e : F ⟶ G)

/-- The naturality square on the entire functors at the original index arrow. -/
def square {i k : J} (f : i ⟶ k) :
    (F.map f).toFunctor ⋙ (e.app k).toFunctor ≅
      (e.app i).toFunctor ⋙ (G.map f).toFunctor :=
  eqToIso (congrArg Cat.Hom.toFunctor (e.naturality f))

/-- Read a strict Cat diagram's identity law on underlying functors for the evaluation unit square
of Theorem 7.6. -/
private theorem mapId (L : J ⥤ Cat.{v,u}) (i : J) :
    (L.map (𝟙 i)).toFunctor = 𝟭 (L.obj i) :=
  congrArg Cat.Hom.toFunctor (L.map_id i)

/-- Read a strict Cat diagram's composition law on underlying functors to paste successive
restriction squares in Theorem 7.6. -/
private theorem mapComp (L : J ⥤ Cat.{v,u}) {i k l : J} (f : i ⟶ k) (g : k ⟶ l) :
    (L.map (f ≫ g)).toFunctor = (L.map f).toFunctor ⋙ (L.map g).toFunctor :=
  congrArg Cat.Hom.toFunctor (L.map_comp f g)

/-- Evaluation of the identity isomorphism matches the two strict diagram units and functor unitors. -/
theorem square_id (i : J) :
    square e (𝟙 i) =
      Functor.isoWhiskerRight (eqToIso (mapId F i)) (e.app i).toFunctor ≪≫
        Functor.leftUnitor (e.app i).toFunctor ≪≫ (Functor.rightUnitor (e.app i).toFunctor).symm ≪≫
        Functor.isoWhiskerLeft (e.app i).toFunctor (eqToIso (mapId G i)).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simp [square, eqToHom_map, ← Category.assoc, eqToHom_trans]

/-- Evaluation of the direct composite isomorphism agrees with the pasted
two restriction squares, with both strict diagram compositors visible. -/
theorem square_comp {i k l : J} (f : i ⟶ k) (g : k ⟶ l) :
    square e (f ≫ g) =
      Functor.isoWhiskerRight (eqToIso (mapComp F f g)) (e.app l).toFunctor ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (F.map f).toFunctor (square e g) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (square e f) (G.map g).toFunctor ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (e.app i).toFunctor (eqToIso (mapComp G f g)).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simp [square, eqToHom_map, ← Category.assoc, eqToHom_trans]

end StrictCatNaturality

namespace StrictObjectReindexing

variable {J : Type j} [Category.{h} J] (F : J ⥤ Cat.{v,u})
variable {O : J → Type u} (e : ∀ U, O U ≃ F.obj U)

/-- The strict reindexing of one transported row has its specified map
after applying the original functor equality. -/
theorem diagram_map_of_eq {i k : J} (f : i ⟶ k) (L : F.obj i ⥤ F.obj k)
    (same : (F.map f).toFunctor = L) :
    (lift (e i) (e k) L).toCatHom = (diagram F e).map f := by
  subst L
  rfl

end StrictObjectReindexing

namespace NativeSetFixedTheory.Retained

open SetTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J} {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside) (D : Structure K)

/-- The coherent diagram's map is the earlier actual native fixed context restriction. -/
theorem restrictChanges_eq :
    ((NamedContext.changes D).map (homOfLE R.namedInclusion).op).toFunctor =
      mapChanges (R.contextTotal D) :=
  congrArg (fun a => mapChanges (StrictSetRowTransport.total a)) (R.restrictRow_eq D)

/-- Use both named object equivalences to lift total restriction along a retained inclusion to raw
fixed changes in Theorem 7.6. -/
private abbrev rawLift :
    RawGroupoid R.large D ⥤ RawGroupoid R.small D :=
  StrictObjectReindexing.lift (NamedContext.evaluatedObjects D R.largeContext)
    (NamedContext.evaluatedObjects D R.smallContext) (mapChanges (R.contextTotal D))

/-- Identify pairwise raw restriction with the lift on objects and comparisons to apply strict
diagram naturality in Theorem 7.6. -/
private theorem restrictRawGroupoid_lift :
    R.restrictRawGroupoid D = rawLift R D := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The earlier evaluation square is the naturality equality of the two strict context diagrams. -/
theorem restrictRawEvaluation_eq :
    R.restrictRawGroupoid D ⋙ rawEvaluation R.small D =
      rawEvaluation R.large D ⋙ mapChanges (R.contextTotal D) := by
  rw [R.restrictRawGroupoid_lift D]
  exact StrictObjectReindexing.eval_lift (NamedContext.evaluatedObjects D R.largeContext)
    (NamedContext.evaluatedObjects D R.smallContext) (mapChanges (R.contextTotal D))

/-- The already constructed pairwise raw restriction is the map of the coherent raw diagram. -/
theorem restrictRawGroupoid_eq :
    (R.restrictRawGroupoid D).toCatHom =
      (NamedContext.rawRows (S := S) D).map (homOfLE R.namedInclusion).op := by
  rw [R.restrictRawGroupoid_lift D]
  exact StrictObjectReindexing.diagram_map_of_eq (NamedContext.changes (S := S) D)
    (fun U : (NamedContext S K)ᵒᵖ => NamedContext.evaluatedObjects D U.unop)
    (homOfLE R.namedInclusion).op (mapChanges (R.contextTotal D)) (R.restrictChanges_eq D)

/-- The original pairwise evaluation isomorphism is precisely the equality
transport of the coherent evaluation square. Its unit and composition are
the instances of `StrictCatNaturality.square_id` and `square_comp`. -/
theorem restrictRawEvaluationIso_eqToIso :
    R.restrictRawEvaluationIso D = eqToIso (R.restrictRawEvaluation_eq D) :=
  R.restrictRawEvaluationIso_of_eq D (R.restrictRawEvaluation_eq D)

end NativeSetFixedTheory.Retained
end SHIGURE.SemanticChanges
