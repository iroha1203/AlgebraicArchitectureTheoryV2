import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedNames

/-! # Restriction on actual fixed fibers of nested specified contexts -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory TensorRealization RetainedPointwise.Specified.RawPullbacks

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}

/-- Compose the five injective name maps to express successive fixed substitutions by one
subsignature in Construction 7.5. -/
private def composeNames {A B C : Signature.{u}}
    (g : Subsignature B C) (f : Subsignature A B) : Subsignature A C :=
  ⟨g.val.comp f.val, g.property.1.comp f.property.1,
    g.property.2.1.comp f.property.2.1, g.property.2.2.1.comp f.property.2.2.1,
    g.property.2.2.2.1.comp f.property.2.2.2.1, g.property.2.2.2.2.comp f.property.2.2.2.2⟩

/-- For equal source and target diagrams, use equality on each carrier map to compare the two
pullback actions of Setting 7.1. -/
private theorem domainHom_heq {R : Type u} [CommRing R] {A : Signature.{u}}
    {X Y Z W : TensorDomainStructure.Diagrams R A} (source : X = Z) (target : Y = W)
    {f : X ⟶ Y} {g : Z ⟶ W} (maps : ∀ s, HEq (f.val s).hom (g.val s).hom) : HEq f g := by
  subst Z
  subst W
  exact heq_of_eq (TensorDomainStructure.hom_ext fun s => eq_of_heq (maps s))

/-- Composition of named diagram restriction acts on all diagrams and their native maps. -/
private theorem namedPullback_comp {L M N : Presentation k}
    (f : Subsignature L.signature M.signature) (g : Subsignature M.signature N.signature)
    (R : CommAlgCat.{u} k) :
    domainPullback (fixedNamesSubstitution (P := N) g R) ⋙
      domainPullback (fixedNamesSubstitution (P := M) f R) =
      domainPullback (fixedNamesSubstitution (P := N) (composeNames g f) R) := by
  have objects (D : TensorDomainStructure.Diagrams R N.signature) :
      ((domainPullback (fixedNamesSubstitution (P := N) g R) ⋙
          domainPullback (fixedNamesSubstitution (P := M) f R)).obj D) =
        (domainPullback (fixedNamesSubstitution (P := N) (composeNames g f) R)).obj D :=
    domainStructure_named_comp f.val g.val D
  exact Functor.hext objects (fun X Y _ => domainHom_heq (objects X) (objects Y) (fun _ => HEq.rfl))

/-- Use the surviving shared names in the selected theory to form the fixed reduct square of
Construction 7.5. -/
private abbrev retainedNames (n : Subsignature K P.signature) (U : Context P) :=
  RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K) n U

/-- Use the inclusion into the original shared signature to identify the restricted datum under
nested contexts in Construction 7.5. -/
private abbrev sharedNames (n : Subsignature K P.signature) (U : Context P) :=
  RetainedPointwise.Specified.sharedNames (K := RawShared.presentation (k := k) K) n U

/-- Pull back domain diagrams along the induced inclusion of shared preimages to restrict the fixed
fiber of Construction 7.5. -/
private abbrev sharedRestriction (n : Subsignature K P.signature)
    {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k) :=
  domainPullback (fixedNamesSubstitution (P := (rawContext n V).selected)
    (contextBetweenNames (rawContext_mono n h)) R)

/-- On nested contexts the native restriction and the retained named reduct commute. -/
theorem nestedFixedReductSquare (n : Subsignature K P.signature)
    {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k) :
    Context.models h R ⋙ fixedReduct (P := U.selected) (retainedNames n U) R =
      fixedReduct (P := V.selected) (retainedNames n V) R ⋙ sharedRestriction n h R := by
  let u := retainedNames n U
  let v := retainedNames n V
  let a := contextBetweenNames h
  let b := contextBetweenNames (rawContext_mono n h)
  let i := (modelProperty V.selected R).ι
  have named : composeNames a u = composeNames v b := Subtype.ext (nestedRetainedNameSquare n h)
  have read := RetainedPointwise.Specified.forgetNamed (Context.between h) a rfl rfl rfl R
  calc
    _ = (Context.models h R ⋙ (modelProperty U.selected R).ι) ⋙
        domainPullback (fixedNamesSubstitution (P := U.selected) u R) :=
      (Functor.assoc (Context.models h R) (modelProperty U.selected R).ι
        (domainPullback (fixedNamesSubstitution (P := U.selected) u R))).symm
    _ = (i ⋙ domainPullback (fixedNamesSubstitution (P := V.selected) a R)) ⋙
        domainPullback (fixedNamesSubstitution (P := U.selected) u R) :=
      congrArg (fun F => F ⋙ domainPullback (fixedNamesSubstitution (P := U.selected) u R)) read
    _ = i ⋙ domainPullback (fixedNamesSubstitution (P := V.selected) (composeNames a u) R) := by
      rw [Functor.assoc, namedPullback_comp (L := (rawContext n U).selected) (M := U.selected) u a R]
    _ = i ⋙ domainPullback (fixedNamesSubstitution (P := V.selected) (composeNames v b) R) := by
      rw [named]
    _ = _ := by
      simpa only [fixedReduct, Functor.assoc] using
        congrArg (fun F => i ⋙ F) (namedPullback_comp (L := (rawContext n U).selected)
          (M := (rawContext n V).selected) b v R).symm

/-- The shared datum of the smaller context is the actual restriction of the larger one. -/
theorem nestedRetainedDatum (n : Subsignature K P.signature) {U V : Context P}
    (h : U ≤ V) (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K) :
    (sharedRestriction n h R).obj
        (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n V R D) =
      RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n U R D := by
  let v := sharedNames n V
  let u := sharedNames n U
  let b := contextBetweenNames (rawContext_mono n h)
  have named : composeNames v b = u := Subtype.ext (nestedSharedNameTriangle n h)
  calc
    _ = (domainPullback (fixedNamesSubstitution (P := RawShared.presentation (k := k) K)
      (composeNames v b) R)).obj D :=
      Functor.congr_obj (namedPullback_comp (L := (rawContext n U).selected)
        (M := (rawContext n V).selected) b v R) D
    _ = _ := congrArg (fun names =>
      (domainPullback (fixedNamesSubstitution (P := RawShared.presentation (k := k) K) names R)).obj D) named

/-- The actual native context restriction sends every independent fixed model and map to the smaller fiber. -/
def nestedContextAt (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V)
    (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K) :
    FixedModels (P := V.selected) (retainedNames n V) R
        (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n V R D) ⥤
      FixedModels (P := U.selected) (retainedNames n U) R
        (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n U R D) := by
  let dV := RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n V R D
  let dU := RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n U R D
  let old := FixedModels (P := V.selected) (retainedNames n V) R dV
  let M := sharedRestriction n h R
  refine Functor.Fiber.inducedFunctor
    (F := (Functor.Fiber.fiberInclusion : old ⥤ Specified.Models V.selected R) ⋙ Context.models h R) ?_
  change Functor.Fiber.fiberInclusion ⋙ (Context.models h R ⋙ fixedReduct (retainedNames n U) R) =
    (Functor.const old).obj dU
  rw [nestedFixedReductSquare n h R, ← Functor.assoc, Functor.Fiber.fiberInclusion_comp_eq_const]
  have constant : ((Functor.const old).obj dV) ⋙ M = (Functor.const old).obj (M.obj dV) :=
    Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (M.map_id dV))
  exact constant.trans (congrArg (Functor.const old).obj (nestedRetainedDatum n h R D))

/-- Forgetting fixedness reads the entire original specified context functor. -/
theorem nestedContextAt_forget (n : Subsignature K P.signature) {U V : Context P} (h : U ≤ V)
    (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K) :
    nestedContextAt n h R D ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Context.models h R := rfl

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
