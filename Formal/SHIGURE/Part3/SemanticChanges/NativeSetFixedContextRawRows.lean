import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetContextRowTransportCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContextComparisons

/-! # Strict context diagrams of raw changes and their actual evaluations

The original object equivalences have strict inverse functors when the
raw category is induced from the actual change groupoid. Transport by
these inverse functors computes the same whole restriction, and both raw
unit and composition laws follow before specializing to native Set.
-/

universe u j h v w

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory Opposite

namespace StrictObjectReindexing

variable {A B C X Y Z : Type*} [Category* A] [Category* B] [Category* C]

/-- Read original raw objects and actual comparison arrows along the object bijection. -/
def read (e : X ≃ A) : A ⥤ InducedCategory A e where
  obj := e.symm
  map f := InducedCategory.homMk
    (eqToHom (e.apply_symm_apply _) ≫ f ≫ eqToHom (e.apply_symm_apply _).symm)
  map_id U := by
    apply InducedCategory.hom_ext
    simp only [InducedCategory.homMk_hom, InducedCategory.id_hom, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  map_comp f g := by
    apply InducedCategory.hom_ext
    simp only [InducedCategory.homMk_hom, InducedCategory.comp_hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Readback followed by evaluation recovers the original entire model and comparison functor. -/
theorem read_eval (e : X ≃ A) : read e ⋙ inducedFunctor e = 𝟭 A :=
  CategoryTheory.Functor.ext (fun U => e.apply_symm_apply U) (fun _ _ _ => rfl)

/-- Evaluating and reading back recovers every whole raw object and comparison. -/
theorem eval_read (e : X ≃ A) : inducedFunctor e ⋙ read e = 𝟭 (InducedCategory A e) := by
  refine CategoryTheory.Functor.ext (fun U => e.symm_apply_apply U) ?_
  intro U V f
  let E := inducedFunctor e
  apply (fullyFaithfulInducedFunctor e).map_injective
  change eqToHom (e.apply_symm_apply (e U)) ≫ E.map f ≫
    eqToHom (e.apply_symm_apply (e V)).symm =
      E.map (eqToHom (e.symm_apply_apply U) ≫ f ≫
        eqToHom (e.symm_apply_apply V).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- Restrict a raw comparison through the actual functor on all original changes. -/
def lift (e : X ≃ A) (p : Y ≃ B) (L : A ⥤ B) :
    InducedCategory A e ⥤ InducedCategory B p :=
  inducedFunctor e ⋙ L ⋙ read p

/-- Lifting the identity returns the identity on raw changes. -/
theorem lift_id (e : X ≃ A) : lift e e (𝟭 A) = 𝟭 (InducedCategory A e) := by
  simp only [lift, Functor.id_comp, eval_read]

/-- Lifting consecutive transports agrees with lifting their composite. -/
theorem lift_comp (e : X ≃ A) (p : Y ≃ B) (q : Z ≃ C) (L : A ⥤ B) (M : B ⥤ C) :
    lift e p L ⋙ lift p q M = lift e q (L ⋙ M) := by
  calc
    _ = inducedFunctor e ⋙ L ⋙ (read p ⋙ inducedFunctor p) ⋙ M ⋙ read q := by
      simp only [lift, Functor.assoc]
    _ = _ := by simp only [read_eval, lift, Functor.id_comp, Functor.assoc]

/-- Evaluation of the whole raw restriction is the actual original change functor. -/
theorem eval_lift (e : X ≃ A) (p : Y ≃ B) (L : A ⥤ B) :
    lift e p L ⋙ inducedFunctor p = inducedFunctor e ⋙ L := by
  calc
    _ = inducedFunctor e ⋙ L ⋙ (read p ⋙ inducedFunctor p) := by
      simp only [lift, Functor.assoc]
    _ = _ := by simp only [read_eval, Functor.comp_id]

section Diagram

variable {L : Type*} [Category* L] (F : L ⥤ Cat.{v,w})
variable {O : L → Type w} (e : ∀ U, O U ≃ F.obj U)

/-- Read all objects and comparisons of a strict diagram along its object bijections. -/
def diagram : L ⥤ Cat.{v,w} where
  obj U := Cat.of (InducedCategory (F.obj U) (e U))
  map {U V} f := (lift (e U) (e V) (F.map f).toFunctor).toCatHom
  map_id U := by
    apply Cat.ext
    change lift (e U) (e U) (F.map (𝟙 U)).toFunctor = 𝟭 _
    have hm : (F.map (𝟙 U)).toFunctor = 𝟭 (F.obj U) :=
      congrArg Cat.Hom.toFunctor (F.map_id U)
    rw [hm]
    exact lift_id (e U)
  map_comp {U V W} f g := by
    apply Cat.ext
    change lift (e U) (e W) (F.map (f ≫ g)).toFunctor =
      lift (e U) (e V) (F.map f).toFunctor ⋙ lift (e V) (e W) (F.map g).toFunctor
    rw [Functor.map_comp, Cat.Hom.comp_toFunctor, lift_comp]

/-- Evaluation is natural on the entire reindexed diagram. -/
def diagramEval : diagram F e ⟶ F where
  app U := (inducedFunctor (e U)).toCatHom
  naturality {U V} f := by
    apply Cat.ext
    exact eval_lift (e U) (e V) (F.map f).toFunctor

end Diagram

end StrictObjectReindexing

namespace NativeSetFixedTheory.NamedContext

open SetTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J} (D : Structure K)

/-- The underlying actual diagram of whole changes of fixed Set theories. -/
abbrev changes : (NamedContext S K)ᵒᵖ ⥤ Cat :=
  modelRows D ⋙ StrictSetRowTransport.changeRows

/-- Which whole actual change is presented by each original raw object. -/
def evaluatedObjects (U : NamedContext S K) :
    RawChange U.theoryIndex D ≃ ChangeGroupoid (TotalCategory (semantics U.theoryIndex D)) where
  toFun X := ⟨arrow U.theoryIndex D X⟩
  invFun Y := (rawArrowEquiv U.theoryIndex D).symm Y.of
  left_inv X := (rawArrowEquiv U.theoryIndex D).symm_apply_apply X
  right_inv Y := by
    cases Y with
    | mk Y => exact congrArg Core.mk ((rawArrowEquiv U.theoryIndex D).apply_symm_apply Y)

/-- Raw changes form a strict context diagram by readback of actual state transport. -/
def rawRows : (NamedContext S K)ᵒᵖ ⥤ Cat :=
  StrictObjectReindexing.diagram (changes D) (fun U => evaluatedObjects D U.unop)

/-- Whole raw evaluation is strict naturality of context diagrams. -/
def evaluation : rawRows (S := S) D ⟶ changes (S := S) D :=
  StrictObjectReindexing.diagramEval (changes (S := S) D)
    (fun U : (NamedContext S K)ᵒᵖ => evaluatedObjects D U.unop)

end NativeSetFixedTheory.NamedContext
end SHIGURE.SemanticChanges
