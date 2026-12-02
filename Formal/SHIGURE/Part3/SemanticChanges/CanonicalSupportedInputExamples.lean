import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveInterpretations
import Formal.SHIGURE.Part3.SemanticChanges.SupportedInputExamples
import Formal.SHIGURE.Part1.IdentityInterpretation

/-!
# A canonical interpretation with an unused tensor quotient

The declared unary identities of the supported-input module example define
an actual Part I interpretation. Its term meanings are computed on the
independent target, and its shared reference has the empty vocabulary.
The canonical comparison theorem therefore applies although the unused
binary input is not isomorphic to its translated zero quotient.

Implementation notes: generalized tuples are the existing pure tensor
points followed by the rule's own input epimorphism. This construction
uses the full tensor presentation at every profile, without identifying
source and translated quotient inputs at unused profiles.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.CanonicalSupportedInputExamples

open SupportedInputExamples CanonicalPrimitive PrimitiveComparisonSquares

noncomputable section

variable (k : Type) [CommRing k]

/-- The declared signature has no partial operations or relations. -/
private def fullScope : FullDomainTensorSignature signature :=
  ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩

/-- The original full tensor rule supplies pure generalized tuples. -/
private abbrev fullRule := tensorStructureRule k signature fullScope

/-- The original tensor probe is the scalar module with its identity restrictions. -/
private abbrev fullTests := tensorInputPoints k signature fullScope

/-- The rule's actual input epimorphism follows the original full tensor.
Its source input is definitionally the full input of the modified rule. -/
private def inputQuotient (Γ : List Bool) :
    (fullRule k).input Γ ⟶ (rule k).input Γ :=
  (rule k).inputComparison Γ

/-- Every input quotient is epi, including the map onto the unused zero module. -/
private theorem inputQuotient_epi (Γ : List Bool) (A : Bool → ModuleCat k) :
    Epi ((inputQuotient k Γ).app A) :=
  (rule k).inputComparison_epi Γ A

/-- Actual generalized points for the modified module rule are pure tensors
followed by its specified quotient. The original epi detects their arrows. -/
def tests : StructureInputPoints (rule k) where
  Probe := (fullTests k).Probe
  probe := (fullTests k).probe
  tuplePoint P Γ A p := (fullTests k).tuplePoint P Γ A p ≫ (inputQuotient k Γ).app A
  tuplePoint_map P Γ {A B} f p := by
    rw [Category.assoc, ← (inputQuotient k Γ).naturality f, ← Category.assoc,
      (fullTests k).tuplePoint_map]
    rfl
  tuplePoint_restrict {P Q} f Γ A p := by
    rw [(fullTests k).tuplePoint_restrict, Category.assoc]
  tuplePoint_ext Γ A {Y f g} h := by
    letI := inputQuotient_epi k Γ A
    apply (cancel_epi ((inputQuotient k Γ).app A)).mp
    apply (fullTests k).tuplePoint_ext Γ A
    intro P p
    simpa only [Category.assoc] using h P p

/-- No additional Laws restrict the unary identity primitives. -/
def theory : Theory := ⟨signature, Empty, fun name => nomatch name⟩

/-- The original identity term at the first singleton input is its primitive
term, since its only position is retained by identity retyping. -/
private theorem first_identity_term :
    (Interpretation.identity theory).translation.operation (.total false) =
      Term.primitive (.total (sig := signature) false) := by
  change (Term.app (.total (sig := signature) false) (fun i => Term.var (i.mapSorts id)) :
      Term signature [false] false) =
    Term.app (.total (sig := signature) false) (fun i => Term.var i)
  congr 1
  funext s i
  cases i with
  | here => rfl
  | there i => exact nomatch i

/-- Both source identities are interpreted by the actual primitive identity
of the first target sort. Every term has its original typed totality tree. -/
def interpretation : Interpretation theory theory where
  onSort := collapse
  translation := {
    operation := fun op => match op with
      | .total _ => (Term.primitive (.total (sig := signature) false) : Term signature [false] false)
      | .partialOp p => nomatch p
      | .quantity q => nomatch q
    relation := fun r => nomatch r
    partialDomain := fun p => nomatch p }
  total _ := first_identity_term ▸ (Interpretation.identity theory).total false
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves name := nomatch name

/-- The five selected programs have actual target meanings. The nonempty
projection is certified by the genuine primitive-term evaluation theorem. -/
def programs (B : Bool → ModuleCat k) :
    ProgramRealization interpretation (tests k) B where
  total _ := ⟨(rule k).total B false, ProgramTerm.represents_total (tests k) B false⟩
  relation r := nomatch r
  domain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- Genuine program readout and the earlier supported unary readout have the
same actual total arrow, before any comparison family is selected. -/
private theorem written_total (B : Bool → ModuleCat k) (s : Bool) :
    (writtenDiagram (supported k) B (programs k B)).total s =
      ((supported k).diagram (SupportedInputExamples.evaluation k)
        SupportedInputExamples.programs B).total s := rfl

/-- The computed genuine primitive diagram agrees with the actual pulled
model on every declaration. -/
private def primitiveAgreement (B : Bool → ModuleCat k) :
    PrimitiveDiagramAgreement (rule k)
      (PrimitiveDiagram.reindex (rule k) (funext (fun _ => rfl))
        (primitiveAt (rule k) ((pull k).obj B)))
      (writtenDiagram (supported k) B (programs k B)) where
  total s := (written_total k B s).trans (diagram_total_identity k B s) |>.symm
  relation r := nomatch r
  domain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- There are no shared sort or primitive names in this example. -/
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

/-- The empty vocabulary embeds into the two independently named endpoints. -/
private def emptyNames : SignatureNames emptySignature signature where
  onSort name := nomatch name
  onTotal name := nomatch name
  onRel name := nomatch name
  onPartial name := nomatch name
  onQuantity name := nomatch name
  totalArity name := nomatch name
  relInputs name := nomatch name
  partialArity name := nomatch name
  quantityArity name := nomatch name

/-- Every name map of the empty vocabulary is injective. -/
private theorem emptyNames_inclusion : emptyNames.IsInclusion := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro name; exact nomatch name

/-- The actual shared signature fixes no declared names. -/
private def shared : SharedSignature signature signature :=
  ⟨emptySignature, emptyNames, emptyNames⟩

/-- The empty structure is realized in the same module tensor frame. -/
private def emptyRule : StructureRule emptySignature (Cat.of (ModuleCat k)) Unit :=
  tensorPrimitiveRule k emptySignature
    (fun _ => {
      carrier := fun name => nomatch name
      total := fun name => nomatch name
      quantity := fun name => nomatch name })
    (fun _ name => nomatch name) (fun _ name => nomatch name) (fun _ name => nomatch name)

/-- No input profile occurs in the empty shared vocabulary. -/
private theorem empty_support (Γ : List emptySignature.SortType)
    (h : DeclProfile emptySignature Γ) : False := by
  rcases h with ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ <;> exact nomatch name

/-- The shared-input comparison has the same frame and no supported profiles. -/
private def sharedInputs : SupportedInputComparison (emptyRule k) (rule k) emptyNames.onSort where
  sameFrame := rfl
  input _ Γ h := False.elim (empty_support Γ h)
  ordered _ Γ h := False.elim (empty_support Γ h)

/-- The actual reduct keeps exactly the shared declarations, here none. -/
private def reduct : NamedPrimitiveReduct.Realization
    (rule k) (emptyRule k) emptyNames (sharedInputs k) where
  reduct := (Functor.const _).obj ()
  carrier _ name := nomatch name
  primitives _ := {
    total := fun name => nomatch name
    relation := fun name => nomatch name
    domain := fun name => nomatch name
    partialValue := fun name => nomatch name
    quantity := fun name => nomatch name }
  map_carrier _ name := nomatch name

/-- The actual pullback copies the component at the translated sort on
all maps, as required by the canonical interpretation setting. -/
private theorem pull_map : PullbackCarrierMapLaw (rule k) (rule k) (pull k)
    interpretation.onSort (fun _ _ => rfl) := by
  intro A B f s
  change f.val (collapse s) ≫ 𝟙 _ = 𝟙 _ ≫ f.val (collapse s)
  simp only [Category.comp_id, Category.id_comp]

/-- Empty reducts commute with the actual pullback, with no independent
replacement for its map action. -/
private def reference : SharedPullback (sh := shared) (reduct k) (reduct k)
    (P := pull k) (σ := interpretation.onSort) (fun _ _ => rfl) where
  closed := ⟨emptyNames_inclusion, emptyNames_inclusion⟩
  names name := nomatch name
  comparison := eqToIso (by rfl)
  component _ name := nomatch name

/-- Every field of the canonical setting is constructed from the actual
module rule, typed Part I interpretation, program meanings and empty reduct. -/
def data : InterpretationData (sh := shared) (reduct k) (reduct k)
    (pull k) interpretation (tests k) where
  carrier _ _ := rfl
  pull_map := pull_map k
  reference := reference k
  inputs := supported k
  programs := programs k
  agreement := primitiveAgreement k

/-- Put an arbitrary module assignment over the unique empty reference. -/
def endpoint (B : Bool → ModuleCat k) : ReferencedPrimitiveModel (reduct k).reduct () :=
  ⟨B, Iso.refl _⟩

/-- The new canonical all-map theorem applies to every pair of module
assignments over the actual empty common reference. -/
noncomputable def allHomEquiv (A B : Bool → ModuleCat k) :=
  (data k).allHomEquiv (endpoint k A) (endpoint k B)

/-- The canonical comparison readout is an equivalence for this same-rule
translation, even though one unused translated input is a zero quotient. -/
theorem readout_equivalence :
    (SharedPullback.readout (data k).reference (data k).target (data k).agreement ()).IsEquivalence :=
  (data k).readout_equivalence ()

/-- The new canonical entry accepts the interpretation while the earlier
all-profile input-comparison requirement is impossible. -/
theorem canonical_accepts_without_unused_iso [Nontrivial k] :
    Nonempty (InterpretationData (sh := shared) (reduct k) (reduct k)
      (pull k) interpretation (tests k)) ∧
      ¬ Nonempty (WrittenInputComparison (rule k) (rule k) collapse) :=
  ⟨⟨data k⟩, not_writtenInputComparison k⟩

/-- The concrete unused binary tensor remains nonisomorphic to the zero
input after passing through the genuine canonical setting. -/
theorem canonical_unused_binary_not_isomorphic [Nontrivial k] :
    IsEmpty ((((rule k).input [false, true]).obj
        ((fun _ => ModuleCat.of k k) ∘ interpretation.onSort)) ≅
      (((rule k).input ([false, true].map interpretation.onSort)).obj
        (fun _ => ModuleCat.of k k))) :=
  unused_binary_not_isomorphic k

end

end SHIGURE.SemanticChanges.CanonicalSupportedInputExamples
