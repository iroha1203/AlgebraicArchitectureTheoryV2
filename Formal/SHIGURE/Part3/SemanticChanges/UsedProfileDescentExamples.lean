import Formal.SHIGURE.Part3.SemanticChanges.OriginalInterpretationData
import Formal.SHIGURE.Part3.SemanticChanges.WrittenOriginalPrograms
import Formal.SHIGURE.Part3.SemanticChanges.SupportedInputExamples
import Formal.SHIGURE.Part1.IdentityInterpretation

/-!
# Descent at a used profile without an input isomorphism

The source declares a binary zero operation at two distinct sorts. Its
translation is the target binary zero operation at the repeated first sort.
The common module rule retains the tensor input in the former case and
uses its zero quotient in the latter. The translated value descends along
the actual source presentation although these used inputs are not isomorphic.

Implementation notes: the carrier and input functors are the verified
module rule's own functors. Only the primitive declarations change. The
genuine target program meaning is the primitive graph, and its descended
value is the zero linear map. No input isomorphism is used in this descent.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.UsedProfileDescentExamples

open CanonicalPrimitive PrimitiveComparisonSquares ProgramTerm

noncomputable section

variable (k : Type) [CommRing k]

/-- A binary zero-operation signature with its explicitly chosen input profile. -/
private def binarySignature (Γ : List Bool) : Signature where
  SortType := Bool
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨Γ, false⟩
  relInputs name := nomatch name
  partialArity name := nomatch name
  quantityArity name := nomatch name

/-- The module input presentation is retained exactly, and the one declared
operation is the actual zero linear map on its specified input. -/
private def binaryRule (Γ : List Bool) :
    StructureRule (binarySignature Γ) (Cat.of (ModuleCat k)) (Bool → ModuleCat k) where
  carrier := (SupportedInputExamples.rule k).carrier
  Ambient := (SupportedInputExamples.rule k).Ambient
  view := (SupportedInputExamples.rule k).view
  view_faithful := (SupportedInputExamples.rule k).view_faithful
  input := (SupportedInputExamples.rule k).input
  positionalInput := (SupportedInputExamples.rule k).positionalInput
  inputIso := (SupportedInputExamples.rule k).inputIso
  unaryIso := (SupportedInputExamples.rule k).unaryIso
  monoidal := (SupportedInputExamples.rule k).monoidal
  fullInput := (SupportedInputExamples.rule k).fullInput
  fullInput_nil := (SupportedInputExamples.rule k).fullInput_nil
  fullInput_cons := (SupportedInputExamples.rule k).fullInput_cons
  multipleInputComparison := (SupportedInputExamples.rule k).multipleInputComparison
  multipleInputComparison_epi := (SupportedInputExamples.rule k).multipleInputComparison_epi
  pointObject := (SupportedInputExamples.rule k).pointObject
  pointUnit := (SupportedInputExamples.rule k).pointUnit
  nullaryInput := (SupportedInputExamples.rule k).nullaryInput
  total _ _ := ModuleCat.ofHom (R := k) 0
  relation _ name := nomatch name
  domain _ name := nomatch name
  partialValue _ name := nomatch name
  quantity _ name := nomatch name

/-- The source primitive uses the two distinct sort positions. -/
private abbrev sourceRule := binaryRule k [false, true]

/-- The target primitive uses the repeated first sort and its zero quotient. -/
private abbrev targetRule := binaryRule k [false, false]

/-- The source theory has the distinct-sort binary primitive and no extra Laws. -/
private def sourceTheory : Theory :=
  ⟨binarySignature [false, true], Empty, fun name => nomatch name⟩

/-- The target theory has the repeated-sort binary primitive and no extra Laws. -/
private def targetTheory : Theory :=
  ⟨binarySignature [false, false], Empty, fun name => nomatch name⟩

/-- Identity retyping preserves both occurrences of the repeated binary input. -/
private theorem target_identity_term :
    (Interpretation.identity targetTheory).translation.operation (.total ()) =
      Term.primitive (.total (sig := targetTheory.signature) ()) := by
  change (Term.app (.total (sig := targetTheory.signature) ()) (fun i => Term.var (i.mapSorts id)) :
      Term targetTheory.signature [false, false] false) =
    Term.app (.total (sig := targetTheory.signature) ()) (fun i => Term.var i)
  congr 1
  funext s i
  cases i with
  | here => rfl
  | there i =>
    cases i with
    | here => rfl
    | there i => exact nomatch i

/-- The typed interpretation sends both source sorts to the first target
sort and sends its primitive to the actual target primitive term. -/
def interpretation : Interpretation sourceTheory targetTheory where
  onSort := SupportedInputExamples.collapse
  translation := {
    operation := fun op => match op with
      | .total _ => (Term.primitive (.total (sig := targetTheory.signature) ()) :
          Term targetTheory.signature [false, false] false)
      | .partialOp name => nomatch name
      | .quantity name => nomatch name
    relation := fun name => nomatch name
    partialDomain := fun name => nomatch name }
  total _ := target_identity_term ▸ (Interpretation.identity targetTheory).total ()
  quantity name := nomatch name
  partialDefined name := nomatch name
  definedPartial name := nomatch name
  preserves name := nomatch name

private abbrev mode (B : Bool → ModuleCat k) : WrittenStage.Mode.{0,0,1,1,0,1,0,0} (targetRule k) B :=
  WrittenStage.Mode.ordered (Intrinsic.ordered _ B)

/-- The actual source input at the used declaration, in the module category. -/
private abbrev sourceInput (B : Bool → ModuleCat k) : ModuleCat k :=
  ((sourceRule k).input [false, true]).obj (B ∘ SupportedInputExamples.collapse)

/-- The actual target zero input at the translated declaration. -/
private abbrev targetInput (B : Bool → ModuleCat k) : ModuleCat k :=
  ((targetRule k).input [false, false]).obj B

/-- The source input is read in its own tensor presentation, in the common module frame. -/
private def usedView (B : Bool → ModuleCat k) :
    WrittenStage.View (targetRule k) B [false, false] (sourceInput k B) :=
  ⟨sourceWord (r₀ := sourceRule k) (r₁ := targetRule k) rfl interpretation.onSort B [false, true], inferInstance⟩

/-- The target quotient is zero and the source tensor maps to it. -/
private def inputToZero (B : Bool → ModuleCat k) : sourceInput k B ⟶ targetInput k B :=
  ModuleCat.ofHom 0

private theorem wire_toZero (B : Bool → ModuleCat k) :
    WrittenStage.wire (mode k B) (usedView k B) (fun i => i) = some (inputToZero k B) := by
  unfold WrittenStage.wire
  rw [WrittenStage.wordRoute_identity, Option.bind_some]
  apply WrittenStage.View.descend_eq_some
  apply ModuleCat.hom_ext
  ext x
  exact Subsingleton.elim (α := PUnit) _ _

/-- The named target primitive acts on the image of the actual source input. -/
private def sourceGraph (B : Bool → ModuleCat k) : StageValue (sourceInput k B) (B false) :=
  (StageValue.ofTotal (inputToZero k B)).comp (WrittenStage.primitive (targetRule k) B (.total ()))

/-- The context reads its supplied ordered quotient at every profile of this sort map. -/
private def contexts (B : Bool → ModuleCat k) :
    SelectedOriginal.Contexts (r₀ := sourceRule k) interpretation.onSort B rfl (mode k B).originalAlgebra :=
  fun _ => some ()

private theorem source_evaluated (B : Bool → ModuleCat k) (f : Unit) :
    SelectedOriginal.operation interpretation (contexts k B) (.total f) = some (sourceGraph k B) := by
  cases f
  change (((mode k B).originalAlgebra.readTerm (word := (usedView k B).word) (epi := (usedView k B).epi)
    () (Term.primitive (.total ()))).map _) = _
  rw [WrittenStage.originalAlgebra_readTerm (mode k B) (usedView k B)]
  rw [WrittenStage.foldTerm_primitive_atView (mode k B) (.total ()) (usedView k B)
    (inputToZero k B) (wire_toZero k B)]
  rfl

/-- At the generic source input the original computation gives the actual source zero map. -/
private theorem source_zero (B : Bool → ModuleCat k) :
    (sourceGraph k B).holds (𝟙 _) (ModuleCat.ofHom (0 : sourceInput k B →ₗ[k] B false)) := by
  refine ⟨inputToZero k B, Category.id_comp _, ?_⟩
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- The single selected primitive succeeds on the actual source presentation. -/
private def formed (B : Bool → ModuleCat k) : SelectedOriginal.Formed interpretation (contexts k B) where
  total f := by rw [source_evaluated]; rfl
  quantity name := nomatch name
  relation name := nomatch name
  guard name := nomatch name
  partialOp name := nomatch name

/-- Every linear family preserves a binary zero primitive. -/
private theorem zero_square {X X' Y Y' : ModuleCat k} (a : X ⟶ X') (b : Y ⟶ Y') :
    (ModuleCat.ofHom (0 : X →ₗ[k] Y)) ≫ b = a ≫ ModuleCat.ofHom (0 : X' →ₗ[k] Y') := by
  apply ModuleCat.hom_ext
  ext x
  change b.hom 0 = 0
  exact map_zero b.hom

/-- All linear carrier families are actual maps of each binary zero rule. -/
private theorem preserves (Γ : List Bool) (A B : Bool → ModuleCat k)
    (f : ∀ s, A s ⟶ B s) : (binaryRule k Γ).Preserves f where
  total _ := zero_square k _ _
  relation name := nomatch name
  partialOp name := nomatch name
  quantity name := nomatch name

/-- The actual pullback copies the first target carrier and its map to
both source sorts; all of these maps preserve the source zero operation. -/
def pull : (targetRule k).Category ⥤ (sourceRule k).Category where
  obj B := B ∘ SupportedInputExamples.collapse
  map f := ⟨fun s => f.val (SupportedInputExamples.collapse s), preserves k _ _ _ _⟩
  map_id _ := Subtype.ext (funext fun _ => rfl)
  map_comp _ _ := Subtype.ext (funext fun _ => rfl)

/-- The actual source primitive is the generic value of this independent computation. -/
private theorem computes (B : Bool → ModuleCat k) : (formed k B).stages.Computes
    (PrimitiveDiagram.reindex (sourceRule k) (funext (fun _ => rfl))
      (primitiveAt (sourceRule k) ((pull k).obj B))) where
  total f := by
    have root := ((formed k B).reads.1 f).symm.trans (source_evaluated k B f)
    rw [Option.some.inj root]
    exact source_zero k B
  quantity name := nomatch name
  relation name := nomatch name
  partialOp name := nomatch name

/-- The common reference vocabulary is empty. -/
private def emptySignature : Signature where
  SortType := Empty
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity name := nomatch name
  relInputs name := nomatch name
  partialArity name := nomatch name
  quantityArity name := nomatch name

/-- Read precisely the empty set of retained primitive names. -/
private def emptyNames (Γ : List Bool) : SignatureNames emptySignature (binarySignature Γ) where
  onSort name := nomatch name
  onTotal name := nomatch name
  onRel name := nomatch name
  onPartial name := nomatch name
  onQuantity name := nomatch name
  totalArity name := nomatch name
  relInputs name := nomatch name
  partialArity name := nomatch name
  quantityArity name := nomatch name

/-- The empty primitive names are injectively included. -/
private theorem emptyNames_inclusion (Γ : List Bool) : (emptyNames Γ).IsInclusion := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro name; exact nomatch name

/-- The two different binary signatures have the actual empty common subsignature. -/
private def shared : SharedSignature sourceTheory.signature targetTheory.signature :=
  ⟨emptySignature, emptyNames [false, true], emptyNames [false, false]⟩

/-- The common empty structure uses the same module tensor frame. -/
private def emptyRule : StructureRule emptySignature (Cat.of (ModuleCat k)) Unit :=
  tensorPrimitiveRule k emptySignature
    (fun _ => {
      carrier := fun name => nomatch name
      total := fun name => nomatch name
      quantity := fun name => nomatch name })
    (fun _ name => nomatch name) (fun _ name => nomatch name) (fun _ name => nomatch name)

/-- The empty reference vocabulary has no used input profiles. -/
private theorem empty_support (Γ : List emptySignature.SortType) (h : DeclProfile emptySignature Γ) : False := by
  rcases h with ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ <;> exact nomatch name

/-- Only the empty shared vocabulary uses an input-comparison interface. -/
private def sharedInputs (Γ : List Bool) :
    SupportedInputComparison (emptyRule k) (binaryRule k Γ) (emptyNames Γ).onSort where
  sameFrame := rfl
  input _ Λ h := False.elim (empty_support Λ h)
  ordered _ Λ h := False.elim (empty_support Λ h)

/-- Each endpoint reads its actual empty reduct in the same reference category. -/
private def reduct (Γ : List Bool) : NamedPrimitiveReduct.Realization
    (binaryRule k Γ) (emptyRule k) (emptyNames Γ) (sharedInputs k Γ) where
  reduct := (Functor.const _).obj ()
  carrier _ name := nomatch name
  primitives _ := {
    total := fun name => nomatch name
    relation := fun name => nomatch name
    domain := fun name => nomatch name
    partialValue := fun name => nomatch name
    quantity := fun name => nomatch name }
  map_carrier _ name := nomatch name

/-- The pullback's map action is its actual copied linear component. -/
private theorem pull_map : PullbackCarrierMapLaw (sourceRule k) (targetRule k) (pull k)
    interpretation.onSort (fun _ _ => rfl) := by
  intro A B f s
  change f.val (SupportedInputExamples.collapse s) ≫ 𝟙 _ =
    𝟙 _ ≫ f.val (SupportedInputExamples.collapse s)
  simp only [Category.comp_id, Category.id_comp]

/-- Both actual empty reducts commute with the specified pullback. -/
private def reference : SharedPullback (sh := shared) (reduct k [false, true])
    (reduct k [false, false]) (P := pull k) (σ := interpretation.onSort) (fun _ _ => rfl) where
  closed := ⟨emptyNames_inclusion _, emptyNames_inclusion _⟩
  names name := nomatch name
  comparison := eqToIso (by rfl)
  component _ name := nomatch name

/-- A genuine realized interpretation with per-primitive descent accepts
this used binary profile without assuming any input isomorphism. -/
def data : RealizedInterpretationData (sh := shared) (reduct k [false, true])
    (reduct k [false, false]) (pull k) interpretation (fun B => (mode k B).originalAlgebra) (contexts k) where
  carrier _ _ := rfl
  pull_map := pull_map k
  reference := reference k
  formed := formed k
  guards _ name := nomatch name
  computes := computes k

/-- Every source module assignment has its actual empty reference coordinates. -/
private def sourceEndpoint (A : Bool → ModuleCat k) :
    ReferencedPrimitiveModel (reduct k [false, true]).reduct () := ⟨A, Iso.refl _⟩

/-- Every target module assignment has its actual empty reference coordinates. -/
private def targetEndpoint (B : Bool → ModuleCat k) :
    ReferencedPrimitiveModel (reduct k [false, false]).reduct () := ⟨B, Iso.refl _⟩

/-- The new all-map theorem applies to the genuinely descended binary operation. -/
noncomputable def allHomEquiv (A B : Bool → ModuleCat k) :=
  (data k).allHomEquiv (sourceEndpoint k A) (targetEndpoint k B)

/-- The actual comparison readout is an equivalence for this used-profile descent. -/
theorem readout_equivalence :
    (SharedPullback.readout (data k).reference (data k).target (data k).agreement ()).IsEquivalence :=
  (data k).readout_equivalence ()

/-- The nonisomorphic input profile is an actual declared source primitive input. -/
theorem binary_profile_used : DeclProfile sourceTheory.signature [false, true] :=
  DeclProfile.total (S := sourceTheory.signature) ()

/-- At the used binary declaration, the source tensor and the translated
zero input are not isomorphic over any nonzero coefficient ring. -/
theorem used_binary_not_isomorphic [Nontrivial k] :
    IsEmpty ((((sourceRule k).input [false, true]).obj
        ((fun _ => ModuleCat.of k k) ∘ interpretation.onSort)) ≅
      (((targetRule k).input ([false, true].map interpretation.onSort)).obj
        (fun _ => ModuleCat.of k k))) :=
  SupportedInputExamples.unused_binary_not_isomorphic k

/-- Even the supported-isomorphism interface cannot accept this declaration,
whereas the independently constructed primitive-descent data does. -/
theorem not_supported_inputComparison [Nontrivial k] :
    ¬ Nonempty (SupportedInputComparison (sourceRule k) (targetRule k) interpretation.onSort) := by
  rintro ⟨D⟩
  exact (used_binary_not_isomorphic k).false
    (D.input (fun _ => ModuleCat.of k k) [false, true] binary_profile_used)

/-- Genuine per-primitive descent is inhabited together with the failure of
input isomorphism on a used declaration profile. -/
theorem realized_accepts_without_used_iso [Nontrivial k] :
    Nonempty (RealizedInterpretationData (sh := shared) (reduct k [false, true])
      (reduct k [false, false]) (pull k) interpretation (fun B => (mode k B).originalAlgebra) (contexts k)) ∧
      ¬ Nonempty (SupportedInputComparison (sourceRule k) (targetRule k) interpretation.onSort) :=
  ⟨⟨data k⟩, not_supported_inputComparison k⟩

end

end SHIGURE.SemanticChanges.UsedProfileDescentExamples
