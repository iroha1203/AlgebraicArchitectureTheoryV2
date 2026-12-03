import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextModels
import Formal.SHIGURE.Part3.SemanticChanges.DerivedFixedContextEvaluation

/-! # Evaluation of directly restricted comparison presentations

The independent endpoints keep their original fixed structures. At each
interpretation the written syntax realization is recovered from all of
its state maps. Restricting this realization acts on the actual primitive
comparison structure before any state map is read.
-/

open CategoryTheory
open SHIGURE.DeclarationContext.Selected
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j v

noncomputable section

namespace SHIGURE.SemanticChanges.TheoryPresentationData

variable {J : Type j} [Category.{v} J] (D : TheoryPresentationData J)
variable (W : D.DerivedFixedRepresentatives) (U : D.SupportedFixedCtx W)
variable (M : Structure D.fixedSignature)

/-- The two endpoint contexts of an interpretation in a supported declaration family. -/
def writtenPair {i k : J} (f : i ⟶ k) : ComparisonContext.Pair (D.sharedNames i k) (D.representative f) where
  source := U.val.val i
  target := U.val.val k
  translation := U.val.property.1 f
  keeps := fun d kept => D.retained_derivedFixedName W U f d kept

/-- View the actual source endpoint in its retained common vocabulary. -/
private abbrev writtenSource {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels U.val i M) :
    (D.writtenPair W U f).Source (D.sharedNames_closed i k) (D.selectedFixedData U.val i M) :=
  ⟨A.model, A.fixed⟩

/-- The target model keeps all its target declarations while fixing at least the common source vocabulary. -/
private def writtenTarget {i k : J} (f : i ⟶ k) (B : D.SelectedFixedModels U.val k M) :
    (D.writtenPair W U f).Target (D.sharedNames_closed i k) (D.selectedFixedData U.val i M) :=
  ⟨B.model, D.restricted_shared_target U.val (fun d kept => D.retained_derivedFixedName W U f d kept) M B⟩

/-- Actual comparison models over independent strong endpoints at the specified representation. -/
abbrev WrittenRealization {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels U.val i M)
    (B : D.SelectedFixedModels U.val k M) :=
  (D.writtenPair W U f).Realization (D.fixedSorts f) (D.writtenSource W U M f A) (D.writtenTarget W U M f B)

variable {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)

/-- The native and selected left embeddings choose the same fixed carriers at this source. -/
private theorem written_fixed_iff (s : (signature (U.val.val i)).SortType) :
    s ∈ Set.range (D.writtenPair W U f).shared.left.onSort ↔ s ∈ Set.range (D.selectedFixedNames U.val i).onSort :=
  Iff.rfl

/-- Read every actual unary symbol of the written model as a variable component of the derived comparison. -/
def writtenValues (N : D.WrittenRealization W U M f A B) : D.DerivedSymbols W U M f A B := by
  let p := D.writtenPair W U f
  let a := D.writtenSource W U M f A
  let b := D.writtenTarget W U M f B
  let values := nativeSyntaxValues p.shared p.representative (p.fixes_sorts (D.fixedSorts f)) a b N
  let H : D.SelectedSymbolValues U.val M f A B := fun s x =>
    values ⟨s.val, fun h => s.property ((D.written_fixed_iff W U f s.val).1 h)⟩ x
  refine ⟨H, ?_⟩
  have same : D.derivedStateValues W U M f A B H =
      nativeStateMap p.shared p.representative (p.fixes_sorts (D.fixedSorts f)) a b values := by
    funext s x
    classical
    by_cases hs : s ∈ Set.range (D.selectedFixedNames U.val i).onSort
    · rw [derivedStateValues, dif_pos hs,
        nativeStateMap_fixed p.shared p.representative _ a b values s ((D.written_fixed_iff W U f s).2 hs) x]
    · rw [derivedStateValues, dif_neg hs,
        nativeStateMap_variable p.shared p.representative _ a b values s (fun h => hs ((D.written_fixed_iff W U f s).1 h)) x]
  rw [same]
  exact nativeSyntaxValues_preserves p.shared p.representative (p.fixes_sorts (D.fixedSorts f)) a b N

/-- Evaluation of the directly read symbols gives exactly the fixed arrow of the native syntax model. -/
private theorem written_evaluate (N : D.WrittenRealization W U M f A B) :
    FixedModel.Hom.modelHom ((D.derivedFixedPrimitiveMode W U M).evaluate f A B (D.writtenValues W U M f A B N)) =
      (nativeSyntaxReadout (D.writtenPair W U f).shared (D.writtenPair W U f).representative
        ((D.writtenPair W U f).fixes_sorts (D.fixedSorts f)) _ _ N).val := by
  classical
  apply Model.hom_ext
  intro s x
  let p := D.writtenPair W U f
  let a := D.writtenSource W U M f A
  let b := D.writtenTarget W U M f B
  change D.derivedStateValues W U M f A B (D.writtenValues W U M f A B N).val s x =
    (nativeSyntaxReadout p.shared p.representative (p.fixes_sorts (D.fixedSorts f)) a b N).val.hom.onSort s x
  simp only [derivedStateValues]
  by_cases hs : s ∈ Set.range (D.selectedFixedNames U.val i).onSort
  · rw [dif_pos hs, nativeSyntaxReadout_fixed N s ((D.written_fixed_iff W U f s).2 hs) x]
  · rw [dif_neg hs, nativeSyntaxReadout_variable N s (fun h => hs ((D.written_fixed_iff W U f s).1 h)) x]
    rfl

/-- Every admissible state map has a unique written realization over the prescribed endpoints. -/
def writtenValuesEquiv : D.WrittenRealization W U M f A B ≃ D.DerivedSymbols W U M f A B := by
  let p := D.writtenPair W U f
  have bij := nativeSyntaxReadout_bijective p.shared p.representative (p.fixes_sorts (D.fixedSorts f))
    (D.writtenSource W U M f A) (D.writtenTarget W U M f B)
  let F := D.derivedFixedPrimitiveMode W U M
  refine Equiv.ofBijective (D.writtenValues W U M f A B) ⟨?_, ?_⟩
  · intro X Y e
    apply bij.injective
    exact Subtype.ext ((D.written_evaluate W U M f A B X).symm.trans
      ((congrArg (fun H => FixedModel.Hom.modelHom (F.evaluate f A B H)) e).trans (D.written_evaluate W U M f A B Y)))
  · intro H
    let h := F.evaluate f A B H
    have fixes : NativeHomFixes p.shared p.representative (p.fixes_sorts (D.fixedSorts f))
        (D.writtenSource W U M f A) (D.writtenTarget W U M f B) (FixedModel.Hom.modelHom h) := by
      rintro _ ⟨s, rfl⟩ x
      exact FixedModel.Hom.fixes h s x
    obtain ⟨N, same⟩ := bij.surjective ⟨FixedModel.Hom.modelHom h, fixes⟩
    refine ⟨N, ?_⟩
    have eval : F.evaluate f A B (D.writtenValues W U M f A B N) = h :=
      FixedModel.Hom.ext ((D.written_evaluate W U M f A B N).trans (congrArg Subtype.val same))
    exact (F.recover_evaluate f A B _).symm.trans
      ((congrArg (F.recover f A B) eval).trans (F.recover_evaluate f A B H))

variable {U V : D.SupportedFixedCtx W}

/-- The chosen fixed restriction has as its underlying structure the ordinary typed named reduct. -/
private theorem endpoint_reduct (h : U ≤ V) (i : J) (A : D.SelectedFixedModels V.val i M) :
    (namesOfLE (h i)).restrict A.model.obj =
      ((D.fixedRestriction (U := U.val) (V := V.val) h i M).obj A).model.obj :=
  congrArg (fun R : Model (theory (V.val.val i)) ⥤ Model (theory (U.val.val i)) => (R.obj A.model).obj)
    (Copying.restrictNativePresentation_eq (h i))

/-- Restrict the actual comparison model along its primitive name inclusion before reading its state symbols. -/
def restrictWritten (h : U ≤ V) {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels V.val i M)
    (B : D.SelectedFixedModels V.val k M) (N : D.WrittenRealization W V M f A B) :
    D.WrittenRealization W U M f ((D.fixedRestriction (U := U.val) (V := V.val) h i M).obj A)
      ((D.fixedRestriction (U := U.val) (V := V.val) h k M).obj B) :=
  let p := D.writtenPair W U f
  let q := D.writtenPair W V f
  let raw := p.restrictRealization q (h i) (h k) (D.fixedSorts f) N
  { model := raw.model
    sourceEq := raw.sourceEq.trans (D.endpoint_reduct W M h i A)
    targetEq := raw.targetEq.trans (D.endpoint_reduct W M h k B) }

/-- Replacing independent endpoint identifications does not change the readout of an actual syntax model. -/
private theorem rebase_readout {P Q : Theory} (S : SharedSignature P.signature Q.signature)
    {closed : S.IsSubsignature} (u : Interpretation P Q) (c : S.FixesSorts u.onSort)
    {M M' : Structure S.signature}
    {A : FixedSource (closed := closed) (data := M) S} {B : FixedTarget (closed := closed) (data := M) S}
    {A' : FixedSource (closed := closed) (data := M') S} {B' : FixedTarget (closed := closed) (data := M') S}
    (N : NativeSyntaxRealization S u c A B) (N' : NativeSyntaxRealization S u c A' B')
    (same : N.model = N'.model) (s : P.signature.SortType)
    (x : A.model.obj.carrier s) (y : A'.model.obj.carrier s) (xy : HEq x y) :
    HEq ((nativeSyntaxReadout S u c A B N).val.hom.onSort s x)
      ((nativeSyntaxReadout S u c A' B' N').val.hom.onSort s y) := by
  classical
  rcases N with ⟨raw, l, r⟩
  rcases N' with ⟨raw', l', r'⟩
  cases same
  by_cases fixed : s ∈ Set.range S.left.onSort
  · rw [nativeSyntaxReadout_fixed (A := A) (B := B) _ s fixed x,
      nativeSyntaxReadout_fixed (A := A') (B := B') _ s fixed y]
    exact (cast_heq _ x).trans (xy.trans (cast_heq _ y).symm)
  · rw [nativeSyntaxReadout_variable (A := A) (B := B) _ s fixed x,
      nativeSyntaxReadout_variable (A := A') (B := B') _ s fixed y]
    simp only [nativeSyntaxValues_apply]
    apply (cast_heq _ _).trans
    apply HEq.trans _ (cast_heq _ _).symm
    apply heq_of_eq
    apply congrArg (fun z => raw.obj.total (.inr ⟨s, fixed⟩) (Assignment.cons z Assignment.empty))
    exact eq_of_heq ((cast_heq _ x).trans (xy.trans (cast_heq _ y).symm))

/-- Each component of the actual directly restricted model reads the original state map at that same position. -/
theorem restrictWritten_component (h : U ≤ V) {i k : J} (f : i ⟶ k)
    (A : D.SelectedFixedModels V.val i M) (B : D.SelectedFixedModels V.val k M) (N : D.WrittenRealization W V M f A B)
    (s : (signature (U.val.val i)).SortType)
    (x : ((D.fixedRestriction (U := U.val) (V := V.val) h i M).obj A).model.obj.carrier s)
    (y : A.model.obj.carrier ((namesOfLE (h i)).onSort s)) (xy : HEq x y) :
    let E := D.derivedFixedPrimitiveMode W U M
    let F := D.derivedFixedPrimitiveMode W V M
    HEq ((FixedModel.Hom.modelHom (E.evaluate f _ _
      (D.writtenValues W U M f _ _ (D.restrictWritten W M h f A B N)))).hom.onSort s x)
      ((FixedModel.Hom.modelHom (F.evaluate f A B (D.writtenValues W V M f A B N))).hom.onSort
        ((namesOfLE (h i)).onSort s) y) := by
  let p := D.writtenPair W U f
  let q := D.writtenPair W V f
  let raw := p.restrictRealization q (h i) (h k) (D.fixedSorts f) N
  dsimp only
  rw [D.written_evaluate W U M, D.written_evaluate W V M]
  exact (rebase_readout p.shared p.representative (p.fixes_sorts (D.fixedSorts f))
    (D.restrictWritten W M h f A B N) raw rfl s x y xy).trans
      (heq_of_eq (p.restrictRealization_readout q (D.fixedSorts f) (h i) (h k) N s y))

/-- Model restriction acts on a retained carrier by the original morphism, independently of the chosen model implementation. -/
private theorem same_map_component {P : PrimitivePresentation} {U V : DeclarationContext P} (h : U ≤ V)
    (F : Model (theory V) ⥤ Model (theory U)) (eqn : F = Copying.restrictNativePresentation h)
    {A B : Model (theory V)} (f : A ⟶ B) (s : (signature U).SortType)
    (x : (F.obj A).obj.carrier s) (y : A.obj.carrier ((namesOfLE h).onSort s)) (xy : HEq x y) :
    HEq ((F.map f).hom.onSort s x) (f.hom.onSort ((namesOfLE h).onSort s) y) := by
  subst F
  cases eq_of_heq xy
  rfl

/-- Postcomposition with equality transport changes only the identified output carrier of a fixed model arrow. -/
private theorem fixed_transport_heq {T : Theory} {K : Signature} {n : Subsignature K T.signature}
    {M : Structure K} {A B C : FixedModel T n M} (f : A ⟶ B) (e : B = C)
    (s : T.signature.SortType) (x : A.model.obj.carrier s) :
    HEq ((FixedModel.Hom.modelHom (f ≫ eqToHom e)).hom.onSort s x)
      ((FixedModel.Hom.modelHom f).hom.onSort s x) := by
  cases e
  rw [eqToHom_refl, Category.comp_id]

/-- The evaluation of the directly restricted written presentation is the declared restriction on the source
arrow followed by the actual pullback interchange on the target endpoint. -/
theorem restrictWritten_evaluate (h : U ≤ V) {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels V.val i M)
    (B : D.SelectedFixedModels V.val k M) (N : D.WrittenRealization W V M f A B) :
    let E := D.derivedFixedPrimitiveMode W U M
    let F := D.derivedFixedPrimitiveMode W V M
    E.evaluate f _ _ (D.writtenValues W U M f _ _ (D.restrictWritten W M h f A B N)) =
      (D.fixedRestriction (U := U.val) (V := V.val) h i M).map (F.evaluate f A B (D.writtenValues W V M f A B N)) ≫
      (eqToIso (D.derivedRestriction_pullback_eq W h M f)).hom.app B := by
  let F := D.derivedFixedPrimitiveMode W V M
  let g := F.evaluate f A B (D.writtenValues W V M f A B N)
  let r := (D.fixedRestriction (U := U.val) (V := V.val) h i M).map g
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  let y := cast (congrArg (fun t => t.carrier s) (D.endpoint_reduct W M h i A).symm) x
  have pos : HEq x y := (cast_heq _ x).symm
  have direct := D.restrictWritten_component W M h f A B N s x y pos
  have mapped := same_map_component (h i) (D.restriction (U := U.val) (V := V.val) h i)
    (Copying.restrictNativePresentation_eq (h i)).symm (FixedModel.Hom.modelHom g) s x y pos
  have interchange := fixed_transport_heq r
    (congrArg (fun L => L.obj B) (D.derivedRestriction_pullback_eq W h M f)) s x
  apply eq_of_heq
  simpa only [eqToIso.hom, eqToHom_app] using direct.trans (mapped.symm.trans interchange.symm)

/-- The independently restricted syntax symbols agree with the existing primitive coefficient action. -/
theorem restrictWritten_symbols (h : U ≤ V) {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels V.val i M)
    (B : D.SelectedFixedModels V.val k M) (N : D.WrittenRealization W V M f A B) :
    D.writtenValues W U M f _ _ (D.restrictWritten W M h f A B N) =
      (D.derivedFixedPrimitiveMode W V M).transportSymbols (D.derivedFixedPrimitiveMode W U M)
        (D.derivedFixedContextRestriction W h M) f A B (D.writtenValues W V M f A B N) := by
  let E := D.derivedFixedPrimitiveMode W U M
  apply (E.recover_evaluate f _ _ _).symm.trans
  exact congrArg (E.recover f _ _) (D.restrictWritten_evaluate W M h f A B N)

end SHIGURE.SemanticChanges.TheoryPresentationData
