import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedNames

/-! # Native restriction on the entire fixed fiber of a nested ordinary tensor context -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory TensorRealization

/-- Compute the composite of two name substitutions over a commutative ring to verify the Tensor
restriction formula of Setting 7.1. -/
private theorem namedPrograms_comp {R : Type u} [CommRing R] {P Q W : Signature.{u}}
    (g : SignatureNames Q W) (f : SignatureNames P Q) :
    (Substitution.ofNames (k := R) g).comp (.ofNames f) = .ofNames (g.comp f) := by
  apply subst_ext_pointwise
    (i := (Substitution.ofNames (k := R) g).comp (.ofNames f))
    (j := Substitution.ofNames (k := R) (g.comp f)) rfl
  · intro op
    exact (comp_names_inner_total (.ofNames g) f op).trans
      ((RetainedPointwise.namedTotal g (f.onTotal op)).trans
        (RetainedPointwise.namedTotal (g.comp f) op).symm)
  · intro q
    exact (comp_names_inner_quantity (.ofNames g) f q).trans
      ((RetainedPointwise.namedQuantity g (f.onQuantity q)).trans
        (RetainedPointwise.namedQuantity (g.comp f) q).symm)

/-- Use composition of name substitutions to replace two Tensor pullbacks by one in the reduct
square of Setting 7.1. -/
private theorem namedPullback_comp {R : Type u} [CommRing R] {P Q W : Signature.{u}}
    (g : SignatureNames Q W) (f : SignatureNames P Q) :
    TensorTheory.pullback (.ofNames (k := R) g) ⋙ TensorTheory.pullback (.ofNames f) =
      TensorTheory.pullback (.ofNames (g.comp f)) := by
  rw [TensorTheory.pullback_comp, namedPrograms_comp]

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}

/-- Select the shared primitive names surviving in the given context for the fixed reduct in
Construction 7.5. -/
private abbrev targetNames (n : Subsignature K P.signature) (U : Context P) :=
  RetainedPointwise.retainedNames (K := sharedPrimitiveTheory n) n U

/-- Restrict the given Tensor structure to the surviving names to specify the target fiber of the
Construction 7.5 restriction. -/
private abbrev targetData (n : Subsignature K P.signature) (U : Context P)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K) :=
  RetainedPointwise.retainedData (K := sharedPrimitiveTheory n) n U R D

/-- Pull back along the inclusion of shared contexts induced by nesting to compare the two fixed
reducts of Construction 7.5. -/
private abbrev sharedRestriction (n : Subsignature K P.signature) {U V : Context P}
    (h : U ≤ V) (R : CommAlgCat.{u} k) :=
  TensorTheory.pullback (.ofNames (k := R) (Context.namesOfLE (nestedSharedContext_mono n h)).val)

/-- Native context restriction commutes with the fixed ordinary named reduct. -/
theorem nestedFixedReductSquare (n : Subsignature K P.signature) {U V : Context P}
    (h : U ≤ V) (R : CommAlgCat.{u} k) :
    Context.models h R ⋙ fixedReduct (P := U.selected) (targetNames n U) R =
      fixedReduct (P := V.selected) (targetNames n V) R ⋙ sharedRestriction n h R := by
  let i := (modelsProperty V.selected R).ι
  let a := (Context.namesOfLE h).val
  let b := (Context.namesOfLE (nestedSharedContext_mono n h)).val
  let u := (targetNames n U).val
  let v := (targetNames n V).val
  change (i ⋙ TensorTheory.pullback ((Substitution.ofNames (k := k) a).mapScalars (algebraMap k R))) ⋙
      TensorTheory.pullback (.ofNames (k := R) u) =
    (i ⋙ TensorTheory.pullback (.ofNames (k := R) v)) ⋙ TensorTheory.pullback (.ofNames (k := R) b)
  rw [mapScalars_names]
  calc
    _ = i ⋙ (TensorTheory.pullback (.ofNames (k := R) a) ⋙ TensorTheory.pullback (.ofNames (k := R) u)) :=
      Functor.assoc _ _ _
    _ = i ⋙ TensorTheory.pullback (.ofNames (k := R) (a.comp u)) :=
      congrArg (fun F => i ⋙ F) (namedPullback_comp (R := R) a u)
    _ = i ⋙ TensorTheory.pullback (.ofNames (k := R) (v.comp b)) :=
      congrArg (fun names => i ⋙ TensorTheory.pullback (.ofNames (k := R) names))
        (nestedRetainedNameSquare n h)
    _ = i ⋙ (TensorTheory.pullback (.ofNames (k := R) v) ⋙ TensorTheory.pullback (.ofNames (k := R) b)) :=
      congrArg (fun F => i ⋙ F) (namedPullback_comp (R := R) v b).symm
    _ = _ := (Functor.assoc _ _ _).symm

/-- The smaller retained datum is the actual original restriction of the larger retained datum. -/
theorem nestedRetainedDatum (n : Subsignature K P.signature) {U V : Context P}
    (h : U ≤ V) (R : CommAlgCat.{u} k) (D : TensorStructure R K) :
    (sharedRestriction n h R).obj (targetData n V R D) = targetData n U R D := by
  let shared := nestedSharedContext_mono n h
  have programs :
      (Substitution.ofNames (k := R) (nestedSharedContext n V).names.val).comp
          (.ofNames (Context.namesOfLE shared).val) =
        .ofNames (nestedSharedContext n U).names.val := by
    have original := congrArg (fun t => Substitution.mapScalars t (algebraMap k R))
      (Context.namesOfLE_square (k := k) shared)
    simpa only [mapScalars_comp_subst, mapScalars_names] using original
  have row :
      TensorTheory.pullback (.ofNames (k := R) (nestedSharedContext n V).names.val) ⋙
          TensorTheory.pullback (.ofNames (Context.namesOfLE shared).val) =
        TensorTheory.pullback (.ofNames (nestedSharedContext n U).names.val) := by
    rw [TensorTheory.pullback_comp, programs]
  exact Functor.congr_obj row D

/-- Restrict every actual fixed model and every whole map, using only the original nested contexts and datum. -/
def nestedContextAt (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K) :
    RetainedPointwise.TargetFixedModels (K := sharedPrimitiveTheory n) n V R D ⥤
      RetainedPointwise.TargetFixedModels (K := sharedPrimitiveTheory n) n U R D := by
  let source := RetainedPointwise.TargetFixedModels (K := sharedPrimitiveTheory n) n V R D
  refine Functor.Fiber.inducedFunctor
    (F := (Functor.Fiber.fiberInclusion : source ⥤ TensorTheory.Models V.selected R) ⋙ Context.models h R) ?_
  change Functor.Fiber.fiberInclusion ⋙
    (Context.models h R ⋙ fixedReduct (targetNames n U) R) = (Functor.const source).obj (targetData n U R D)
  rw [nestedFixedReductSquare n h R, ← Functor.assoc, Functor.Fiber.fiberInclusion_comp_eq_const]
  let M := sharedRestriction n h R
  have constant : ((Functor.const source).obj (targetData n V R D)) ⋙ M =
      (Functor.const source).obj (M.obj (targetData n V R D)) :=
    Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (M.map_id _))
  exact constant.trans (congrArg (Functor.const source).obj (nestedRetainedDatum n h R D))

/-- Forgetting fixedness reads the entire original native model restriction. -/
theorem nestedContextAt_forget (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K) :
    nestedContextAt n h R D ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Context.models h R := rfl

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
