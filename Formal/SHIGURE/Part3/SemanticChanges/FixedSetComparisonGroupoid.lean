import Formal.SHIGURE.Part3.SemanticChanges.SetComparisonSyntax

/-!
# All comparisons of fixed-data set changes

The set realization of Theorem 7.6 recovers the whole comparison groupoid
from the actual comparison theory, including every invertible endpoint
square and every noninvertible change object.

## Implementation notes

The permitted interpretation condition says that actual pullback preserves
the selected fixed reduct. This is the fixed-data condition of Setting 7.1,
independent of a candidate change. The fixed semantic categories and their
map constructors are the existing Part I `FixedModel` APIs.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges

variable {P Q : Theory.{u}} (shared : SharedSignature P.signature Q.signature)
variable {closed : shared.IsSubsignature} (u : Interpretation P Q)
variable (compatible : shared.FixesSorts u.onSort) {data : Structure shared.signature}

/-- Setting 7.1 permits only interpretations whose actual pullback preserves
the common fixed structure, including its primitive values and domains. -/
def PreservesFixedData : Prop := ∀ B : FixedTarget (closed := closed) (data := data) shared,
  shared.left.restrict (u.pullbackModel B.model).obj = data

/-- Transport of a target sort to a fixed name identifies the corresponding
component of a target model map with the identity on the common carrier. -/
private theorem fixes_at_target_sort
    {A B : FixedTarget (closed := closed) (data := data) shared} (h : A ⟶ B)
    (s : shared.signature.SortType) (t : Q.signature.SortType) (name : t = shared.right.onSort s) :
    ∃ e : A.model.obj.carrier t = B.model.obj.carrier t,
      ∀ x, (FixedModel.Hom.modelHom h).hom.onSort t x = cast e x := by
  subst t
  exact ⟨(A.carrier_eq s).trans (B.carrier_eq s).symm, FixedModel.Hom.fixes h s⟩

/-- The actual theory pullback on fixed-data models, with every allowed map. -/
noncomputable def fixedModelPullback
    (compatible : shared.FixesSorts u.onSort)
    (preserves : PreservesFixedData (closed := closed) (data := data) shared u) :
    FixedTarget (closed := closed) (data := data) shared ⥤
      FixedSource (closed := closed) (data := data) shared where
  obj B := ⟨u.pullbackModel B.model, preserves B⟩
  map h := FixedModel.Hom.mk (u.pullback.map (FixedModel.Hom.modelHom h)) (by
    intro s x
    obtain ⟨_, fixed⟩ := fixes_at_target_sort shared h s _ (compatible s)
    exact fixed x)
  map_id _ := FixedModel.Hom.ext (Model.hom_ext (fun _ _ => rfl))
  map_comp _ _ := FixedModel.Hom.ext (Model.hom_ext (fun _ _ => rfl))

variable (preserves : PreservesFixedData (closed := closed) (data := data) shared u)

/-- Evaluate the actual comparison symbols into the existing fixed-model
morphism constructor, including its identity-on-fixed-carriers condition. -/
noncomputable def fixedSyntaxReadout
    (preserves : PreservesFixedData (closed := closed) (data := data) shared u)
    (A : FixedSource (closed := closed) (data := data) shared)
    (B : FixedTarget (closed := closed) (data := data) shared)
    (M : NativeSyntaxRealization shared u compatible A B) :
    A ⟶ (fixedModelPullback shared u compatible preserves).obj B :=
  FixedModel.Hom.mk (nativeSyntaxReadout shared u compatible A B M).val (by
    intro s x
    exact (nativeSyntaxReadout shared u compatible A B M).property (shared.left.onSort s) ⟨s, rfl⟩ x)

/-- Strict-endpoint recovery now lands in the actual fixed-data semantic
category, rather than a manually constrained raw function type. -/
theorem fixedSyntaxReadout_bijective
    (A : FixedSource (closed := closed) (data := data) shared)
    (B : FixedTarget (closed := closed) (data := data) shared) :
    Function.Bijective (fixedSyntaxReadout shared u compatible preserves A B) := by
  have classified := nativeSyntaxReadout_bijective shared u compatible A B
  constructor
  · intro M N same
    apply classified.injective
    apply Subtype.ext
    exact congrArg FixedModel.Hom.modelHom same
  · intro h
    have fixes : NativeHomFixes shared u compatible A B (FixedModel.Hom.modelHom h) := by
      rintro _ ⟨s, rfl⟩ x
      exact FixedModel.Hom.fixes h s x
    obtain ⟨M, eq⟩ := classified.surjective ⟨FixedModel.Hom.modelHom h, fixes⟩
    exact ⟨M, FixedModel.Hom.ext (congrArg Subtype.val eq)⟩

/-- Independently varying fixed-data endpoints and an actual comparison-
theory model, with no derivation tree as additional object data. -/
structure NativeComparisonObject where
  /-- The independent admitted source endpoint. -/
  source : FixedSource (closed := closed) (data := data) shared
  /-- The independent admitted target endpoint. -/
  target : FixedTarget (closed := closed) (data := data) shared
  /-- An interpretation of the actual shared signature and written Laws. -/
  syntaxModel : NativeSyntaxRealization shared u compatible source target

/-- Primitive evaluation into the independent semantic endpoints and their
actual state map. -/
noncomputable def nativeSyntaxComma
    (preserves : PreservesFixedData (closed := closed) (data := data) shared u)
    (x : NativeComparisonObject (closed := closed) (data := data) shared u compatible) :
    Comma (𝟭 (FixedSource (closed := closed) (data := data) shared))
      (fixedModelPullback shared u compatible preserves) :=
  ⟨x.source, x.target, fixedSyntaxReadout shared u compatible preserves x.source x.target x.syntaxModel⟩

/-- Construction 7.5's comparison arrows are exactly invertible endpoint
squares commuting with the maps read from all the new symbols. -/
noncomputable abbrev NativeComparisonGroupoid
    (preserves : PreservesFixedData (closed := closed) (data := data) shared u) := InducedCategory
  (Core (Comma (𝟭 (FixedSource (closed := closed) (data := data) shared))
    (fixedModelPullback shared u compatible preserves)))
  (fun x : NativeComparisonObject (closed := closed) (data := data) shared u compatible =>
    (⟨nativeSyntaxComma shared u compatible preserves x⟩ : Core _))

/-- The actual groupoid-level primitive readout of Theorem 7.6. -/
noncomputable def nativeSyntaxGroupoidReadout
    (preserves : PreservesFixedData (closed := closed) (data := data) shared u) :
    NativeComparisonGroupoid shared u compatible preserves ⥤
    Core (Comma (𝟭 (FixedSource (closed := closed) (data := data) shared))
      (fixedModelPullback shared u compatible preserves)) := inducedFunctor _

/-- Theorem 7.6: the actual written set comparison presentation recovers all
independent fixed-data models, every semantic map and every comparison. -/
theorem nativeSyntaxGroupoidReadout_isEquivalence :
    (nativeSyntaxGroupoidReadout shared u compatible preserves).IsEquivalence := by
  let F := nativeSyntaxGroupoidReadout shared u compatible preserves
  refine
    { full := (fullyFaithfulInducedFunctor _).full
      faithful := (fullyFaithfulInducedFunctor _).faithful
      essSurj := F.essSurj_of_surj ?_ }
  rintro ⟨⟨A, B, h⟩⟩
  obtain ⟨M, hm⟩ := (fixedSyntaxReadout_bijective shared u compatible preserves A B).surjective h
  refine ⟨⟨A, B, M⟩, ?_⟩
  exact congrArg (fun g : A ⟶ (fixedModelPullback shared u compatible preserves).obj B =>
    (⟨⟨A, B, g⟩⟩ : Core (Comma (𝟭 _) (fixedModelPullback shared u compatible preserves)))) hm

end SHIGURE.SemanticChanges
