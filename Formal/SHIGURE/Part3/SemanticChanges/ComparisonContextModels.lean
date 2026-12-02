import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextLaws

/-! # Direct restriction of models of the written comparison theory

Restriction acts by the inclusion of primitive names on the entire structure
and every structure map. Both independent endpoints have their own fixed
reduct, and a retained unary comparison operation keeps its original value.
-/

open CategoryTheory
open SHIGURE.DeclarationContext.Selected
open SHIGURE.SemanticChanges.TheoryPresentationData

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ComparisonContext

/-- Restrict a theory model and all its arrows along names carrying each Law to its designated statement. -/
private def byNames {T R : Theory.{u}} (n : SignatureNames T.signature R.signature)
    (label : T.LawName → R.LawName) (law : ∀ i, n.law (T.law i) = R.law (label i)) : Model R ⥤ Model T where
  obj A := ⟨n.restrict A.obj, fun i => (n.restrict_law_iff A.obj (T.law i)).mpr
    ((law i).symm ▸ A.property (label i))⟩
  map h := ObjectProperty.homMk (Copying.restrictNativeMap n h.hom)
  map_id _ := Model.hom_ext fun _ _ => rfl
  map_comp _ _ := Model.hom_ext fun _ _ => rfl

/-- A commuting square of typed names induces an exact square on the underlying structures. -/
private theorem reduct_square {A B C D : Signature.{u}} (l : SignatureNames A B) (m : SignatureNames B D)
    (r : SignatureNames A C) (n : SignatureNames C D) (e : composeNames l m = composeNames r n) (M : Structure D) :
    l.restrict (m.restrict M) = r.restrict (n.restrict M) :=
  (reduct_comp l m M).trans ((congrArg (fun t : SignatureNames A D => t.restrict M) e).trans (reduct_comp r n M).symm)

/-- A named reduct on fixed models uses the smaller fixed vocabulary and all restricted carrier maps. -/
private def fixedByNames {T R : Theory.{u}} {K L : Signature.{u}}
    (n : SignatureNames T.signature R.signature) (label : T.LawName → R.LawName)
    (law : ∀ i, n.law (T.law i) = R.law (label i)) (i : SignatureNames K L)
    (l : Subsignature K T.signature) (r : Subsignature L R.signature)
    (square : composeNames l.val n = composeNames i r.val) (M : Structure L) :
    FixedModel R r M ⥤ FixedModel T l (i.restrict M) where
  obj A := ⟨(byNames n label law).obj A.model, (reduct_square _ _ _ _ square A.model.obj).trans
    (congrArg i.restrict A.fixed)⟩
  map h := FixedModel.Hom.mk ((byNames n label law).map (FixedModel.Hom.modelHom h)) (by
    intro s x
    have e := congrArg (fun t : SignatureNames K R.signature => t.onSort s) square
    obtain ⟨_, fixed⟩ := fixes_at_sort h (i.onSort s) (n.onSort (l.val.onSort s)) e
    exact fixed x)
  map_id _ := FixedModel.Hom.ext (Model.hom_ext fun _ _ => rfl)
  map_comp _ _ := FixedModel.Hom.ext (Model.hom_ext fun _ _ => rfl)

variable {P Q : PrimitivePresentation.{u}} {S : SharedSignature P.signature Q.signature}
    {u₀ : Interpretation P.theory Q.theory}

namespace Pair

variable (U V : Pair S u₀)

/-- Include the part of the common vocabulary retained at the source. -/
def fixedInclusion (j₀ : U.source ≤ V.source) : SignatureNames U.shared.signature V.shared.signature :=
  namesOfLE (show fixedContext S.left U.source ≤ fixedContext S.left V.source from fun _ h => j₀ h)

/-- Independent source endpoint with its chosen fixed data on the retained common vocabulary. -/
abbrev Source (closed : S.IsSubsignature) (M : Structure U.shared.signature) :=
  FixedSource (P := theory U.source) (Q := theory U.target) (closed := U.shared_isSubsignature closed) (data := M) U.shared

/-- Independent target endpoint with that same fixed data and every retained target declaration. -/
abbrev Target (closed : S.IsSubsignature) (M : Structure U.shared.signature) :=
  FixedTarget (P := theory U.source) (Q := theory U.target) (closed := U.shared_isSubsignature closed) (data := M) U.shared

/-- All models and maps of the larger written theory restrict along the actual comparison name inclusion. -/
def modelRestriction (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) (c : S.FixesSorts u₀.onSort) :
    Model (V.writtenTheory c) ⥤ Model (U.writtenTheory c) :=
  byNames (T := U.writtenTheory c) (R := V.writtenTheory c) (U.inclusion V j₀ j₁) (U.inclusionLawName V j₀ j₁ c) (U.inclusion_law V j₀ j₁ c)

/-- All models and maps of the original comparison theory restrict directly to the retained presentation. -/
def ambientModelRestriction (c : S.FixesSorts u₀.onSort) :
    Model (@SharedSignature.comparisonTheory P.theory Q.theory S u₀ c) ⥤ Model (U.writtenTheory c) :=
  byNames (T := U.writtenTheory c) (R := @SharedSignature.comparisonTheory P.theory Q.theory S u₀ c) U.ambient (U.ambientLawName c) (U.ambient_law c)

/-- The source endpoint restricts with its independent structure and chosen fixed reduct. -/
def sourceRestriction (j₀ : U.source ≤ V.source) (closed : S.IsSubsignature) (M : Structure V.shared.signature) :
    V.Source closed M ⥤ U.Source closed ((U.fixedInclusion V j₀).restrict M) :=
  fixedByNames (T := theory U.source) (R := theory V.source) (namesOfLE j₀) (requiredNameOfLE j₀) (namesOfLE_requiredLaw j₀) (U.fixedInclusion V j₀)
    ⟨U.shared.left, (U.shared_isSubsignature closed).1⟩ ⟨V.shared.left, (V.shared_isSubsignature closed).1⟩ rfl M

/-- The target endpoint restricts its full vocabulary while preserving the shared structure selected at the source. -/
def targetRestriction (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) (closed : S.IsSubsignature)
    (M : Structure V.shared.signature) : V.Target closed M ⥤ U.Target closed ((U.fixedInclusion V j₀).restrict M) :=
  fixedByNames (T := theory U.target) (R := theory V.target) (namesOfLE j₁) (requiredNameOfLE j₁) (namesOfLE_requiredLaw j₁) (U.fixedInclusion V j₀)
    ⟨U.shared.right, (U.shared_isSubsignature closed).2⟩ ⟨V.shared.right, (V.shared_isSubsignature closed).2⟩ rfl M

/-- The original fixed structure is read on the fixed names retained by the source context. -/
def ambientFixedData (M : Structure S.signature) : Structure U.shared.signature :=
  (names (fixedContext S.left U.source)).restrict M

/-- Direct restriction of the original fixed source model is independent of the target model. -/
def ambientSourceRestriction (closed : S.IsSubsignature) (M : Structure S.signature) :
    FixedSource (P := P.theory) (Q := Q.theory) (closed := closed) (data := M) S ⥤
      U.Source closed (U.ambientFixedData M) :=
  fixedByNames (T := theory U.source) (R := P.theory) (names U.source) SelectedInterpretation.sourceLaw (ambient_endpoint_law U.source)
    (names (fixedContext S.left U.source)) ⟨U.shared.left, (U.shared_isSubsignature closed).1⟩
    ⟨S.left, closed.1⟩ rfl M

/-- Direct restriction of the original fixed target model retains all its target declarations. -/
def ambientTargetRestriction (closed : S.IsSubsignature) (M : Structure S.signature) :
    FixedTarget (P := P.theory) (Q := Q.theory) (closed := closed) (data := M) S ⥤
      U.Target closed (U.ambientFixedData M) :=
  fixedByNames (T := theory U.target) (R := Q.theory) (names U.target) SelectedInterpretation.sourceLaw (ambient_endpoint_law U.target)
    (names (fixedContext S.left U.source)) ⟨U.shared.right, (U.shared_isSubsignature closed).2⟩
    ⟨S.right, closed.2⟩ rfl M

/-- A realization of the written comparison theory over the supplied independent fixed endpoints. -/
abbrev Realization {closed : S.IsSubsignature} {M : Structure U.shared.signature} (c : S.FixesSorts u₀.onSort)
    (A : U.Source closed M) (B : U.Target closed M) :=
  NativeSyntaxRealization U.shared U.representative (U.fixes_sorts c) A B

/-- Restrict an actual syntax model along the comparison inclusion, over the two independently restricted endpoints. -/
def restrictRealization (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target)
    (c : S.FixesSorts u₀.onSort) {closed : S.IsSubsignature} {M : Structure V.shared.signature}
    {A : V.Source closed M} {B : V.Target closed M} (N : V.Realization c A B) :
    U.Realization c ((U.sourceRestriction V j₀ closed M).obj A) ((U.targetRestriction V j₀ j₁ closed M).obj B) where
  model := (U.modelRestriction V j₀ j₁ c).obj N.model
  sourceEq := (reduct_square _ _ _ _ (U.inclusion_source V j₀ j₁) N.model.obj).trans
    (congrArg (namesOfLE j₀).restrict N.sourceEq)
  targetEq := (reduct_square _ _ _ _ (U.inclusion_target V j₀ j₁) N.model.obj).trans
    (congrArg (namesOfLE j₁).restrict N.targetEq)

/-- Restrict an original syntax model directly and retain its two independent endpoint reduct equations. -/
def restrictAmbientRealization (c : S.FixesSorts u₀.onSort) {closed : S.IsSubsignature} {M : Structure S.signature}
    {A : FixedSource (P := P.theory) (Q := Q.theory) (closed := closed) (data := M) S}
    {B : FixedTarget (P := P.theory) (Q := Q.theory) (closed := closed) (data := M) S}
    (N : NativeSyntaxRealization S u₀ c A B) :
    U.Realization c ((U.ambientSourceRestriction closed M).obj A) ((U.ambientTargetRestriction closed M).obj B) where
  model := (U.ambientModelRestriction c).obj N.model
  sourceEq := (reduct_square _ _ _ _ U.ambient_source N.model.obj).trans
    (congrArg (names U.source).restrict N.sourceEq)
  targetEq := (reduct_square _ _ _ _ U.ambient_target N.model.obj).trans
    (congrArg (names U.target).restrict N.targetEq)

/-- Mapping the single argument of a comparison symbol keeps its value in the sole variable position. -/
private theorem map_singleton {K L : Type u} (n : K → L) {X : L → Type u} {s : K} (x : X (n s)) :
    (Assignment.cons (X := X ∘ n) (Γ := []) x Assignment.empty).mapSorts n =
      Assignment.cons x Assignment.empty :=
  (Assignment.mapSorts_cons n x Assignment.empty).trans (congrArg (Assignment.cons x) (Assignment.eq_empty _))

/-- Reading a retained unary symbol in the named reduct reads the same unary function in the larger structure. -/
private theorem inclusion_value (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target)
    (M : Structure (V.shared.comparisonSignature V.representative.onSort)) (s : U.shared.VariableSort)
    (x : M.carrier (V.shared.leftSort (U.includeVariable V j₀ s).val)) :
    ((U.inclusion V j₀ j₁).restrict M).total (.inr s) (Assignment.cons x Assignment.empty) =
      M.total (.inr (U.includeVariable V j₀ s)) (Assignment.cons x Assignment.empty) := by
  rw [SignatureNames.restrict_total_apply]
  change M.total (.inr (U.includeVariable V j₀ s))
    (Assignment.mapSorts (X := M.carrier) (U.inclusion V j₀ j₁).onSort
      (Assignment.cons (X := M.carrier ∘ (U.inclusion V j₀ j₁).onSort) (s := U.shared.leftSort s.val) x Assignment.empty)) = _
  rw [map_singleton]

/-- Reading a retained unary symbol in the ambient reduct reads the very same original operation. -/
private theorem ambient_value (M : Structure (S.comparisonSignature u₀.onSort)) (s : U.shared.VariableSort)
    (x : M.carrier (S.leftSort (U.ambientVariable s).val)) :
    (U.ambient.restrict M).total (.inr s) (Assignment.cons x Assignment.empty) =
      M.total (.inr (U.ambientVariable s)) (Assignment.cons x Assignment.empty) := by
  rw [SignatureNames.restrict_total_apply]
  change M.total (.inr (U.ambientVariable s))
    (Assignment.mapSorts (X := M.carrier) U.ambient.onSort
      (Assignment.cons (X := M.carrier ∘ U.ambient.onSort) (s := U.shared.leftSort s.val) x Assignment.empty)) = _
  rw [map_singleton]

variable (c : S.FixesSorts u₀.onSort) {closed : S.IsSubsignature}

/-- Reading a new comparison symbol after direct restriction gives its value on the original independent endpoints. -/
theorem restrictRealization_value (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target)
    {M : Structure V.shared.signature} {A : V.Source closed M} {B : V.Target closed M}
    (N : V.Realization c A B) (s : U.shared.VariableSort) (x : A.model.obj.carrier (U.includeVariable V j₀ s).val) :
    nativeSyntaxValues U.shared U.representative (U.fixes_sorts c) _ _ (U.restrictRealization V j₀ j₁ c N) s x =
      nativeSyntaxValues V.shared V.representative (V.fixes_sorts c) A B N (U.includeVariable V j₀ s) x := by
  simp only [nativeSyntaxValues_apply]
  exact congrArg (cast _) (U.inclusion_value V j₀ j₁ N.model.obj s _)

/-- The ambient realization keeps the value of each retained independent state symbol. -/
theorem restrictAmbientRealization_value {M : Structure S.signature}
    {A : FixedSource (P := P.theory) (Q := Q.theory) (closed := closed) (data := M) S}
    {B : FixedTarget (P := P.theory) (Q := Q.theory) (closed := closed) (data := M) S}
    (N : NativeSyntaxRealization S u₀ c A B) (s : U.shared.VariableSort) (x : A.model.obj.carrier s.val.val) :
    nativeSyntaxValues U.shared U.representative (U.fixes_sorts c) _ _ (U.restrictAmbientRealization c N) s x =
      nativeSyntaxValues S u₀ c A B N (U.ambientVariable s) x := by
  simp only [nativeSyntaxValues_apply]
  exact congrArg (cast _) (U.ambient_value N.model.obj s _)

/-- The full readout of the actual model reduct retains the original map on variable and shared sorts alike. -/
theorem restrictRealization_readout (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target)
    {M : Structure V.shared.signature} {A : V.Source closed M} {B : V.Target closed M}
    (N : V.Realization c A B) (s : (signature U.source).SortType) (x : A.model.obj.carrier ((namesOfLE j₀).onSort s)) :
    (nativeSyntaxReadout U.shared U.representative (U.fixes_sorts c) _ _ (U.restrictRealization V j₀ j₁ c N)).val.hom.onSort s x =
      (nativeSyntaxReadout V.shared V.representative (V.fixes_sorts c) A B N).val.hom.onSort ((namesOfLE j₀).onSort s) x := by
  classical
  by_cases h : s ∈ Set.range U.shared.left.onSort
  · rw [nativeSyntaxReadout_fixed (U.restrictRealization V j₀ j₁ c N) s h x,
      nativeSyntaxReadout_fixed N _ ((U.fixed_inclusion_iff V j₀ s).2 h) x]
  · rw [nativeSyntaxReadout_variable (U.restrictRealization V j₀ j₁ c N) s h x,
      nativeSyntaxReadout_variable N _ (fun fixed => h ((U.fixed_inclusion_iff V j₀ s).1 fixed)) x]
    exact U.restrictRealization_value V c j₀ j₁ N ⟨s, h⟩ x

/-- The full readout from the ambient reduct agrees on every retained carrier, including all shared carriers. -/
theorem restrictAmbientRealization_readout {M : Structure S.signature}
    {A : FixedSource (P := P.theory) (Q := Q.theory) (closed := closed) (data := M) S}
    {B : FixedTarget (P := P.theory) (Q := Q.theory) (closed := closed) (data := M) S}
    (N : NativeSyntaxRealization S u₀ c A B) (s : (signature U.source).SortType) (x : A.model.obj.carrier s.val) :
    (nativeSyntaxReadout U.shared U.representative (U.fixes_sorts c) _ _ (U.restrictAmbientRealization c N)).val.hom.onSort s x =
      (nativeSyntaxReadout S u₀ c A B N).val.hom.onSort s.val x := by
  classical
  by_cases h : s ∈ Set.range U.shared.left.onSort
  · rw [nativeSyntaxReadout_fixed (U.restrictAmbientRealization c N) s h x,
      nativeSyntaxReadout_fixed N _ ((U.fixed_iff s).1 h) x]
  · rw [nativeSyntaxReadout_variable (U.restrictAmbientRealization c N) s h x,
      nativeSyntaxReadout_variable N _ (fun fixed => h ((U.fixed_iff s).2 fixed)) x]
    exact U.restrictAmbientRealization_value c N ⟨s, h⟩ x

end Pair
end SHIGURE.SemanticChanges.ComparisonContext
end
