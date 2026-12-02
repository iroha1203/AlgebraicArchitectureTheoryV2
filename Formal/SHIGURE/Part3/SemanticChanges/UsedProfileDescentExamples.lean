import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveProgramDescent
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

open CanonicalPrimitive PrimitiveComparisonSquares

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

/-- The translated primitive is realized by its actual target zero map,
with the intrinsic named-primitive constructor as its proof of meaning. -/
def programs (B : Bool → ModuleCat k) :
    IntrinsicProgramRealization.{0,0,1,1,0,1,0,0} (targetRule k) interpretation B where
  structural := Intrinsic.ordered (targetRule k) B
  total _ := ⟨(targetRule k).total B (), by
    change Intrinsic.Total (Intrinsic.ordered (targetRule k) B)
      (Term.primitive (.total (sig := targetTheory.signature) ())) ((targetRule k).total B ())
    exact Intrinsic.Total.total (r := targetRule k) (B := B)
      (F := Intrinsic.ordered (targetRule k) B) ()⟩
  relation name := nomatch name
  domain name := nomatch name
  partialValue name := nomatch name
  quantity name := nomatch name

/-- The actual source input at the used declaration, in the module category. -/
private abbrev sourceInput (B : Bool → ModuleCat k) : ModuleCat k :=
  ((sourceRule k).input [false, true]).obj (B ∘ SupportedInputExamples.collapse)

/-- The actual target zero input at the translated declaration. -/
private abbrev targetInput (B : Bool → ModuleCat k) : ModuleCat k :=
  ((targetRule k).input [false, false]).obj B

/-- The common ordered word at the source declaration. -/
private abbrev wordInput (B : Bool → ModuleCat k) : ModuleCat k :=
  orderedCarrierWord (sourceRule k) ([false, true].map (B ∘ SupportedInputExamples.collapse))

/-- The source presents its used tensor input by its own ordered-word map. -/
private def sourcePresentation (B : Bool → ModuleCat k) : wordInput k B ⟶ sourceInput k B :=
  orderedInputPresentation (sourceRule k) [false, true] (B ∘ SupportedInputExamples.collapse)

/-- The translated declaration has its actual word map to the zero input. -/
private def targetPresentation (B : Bool → ModuleCat k) : wordInput k B ⟶ targetInput k B :=
  targetWord (S := sourceTheory) (T := targetTheory) (r₀ := sourceRule k) (r₁ := targetRule k)
    rfl interpretation.onSort B [false, true]

/-- A zero value descends through any two actual presentations in modules. -/
private def zeroValue {W X Y V : ModuleCat k} (a : W ⟶ X) (b : W ⟶ Y)
    (v : Y ⟶ V) (hv : v = ModuleCat.ofHom (0 : Y →ₗ[k] V)) : WordDescent.Value a b v where
  value := ModuleCat.ofHom (0 : X →ₗ[k] V)
  factors := by
    rw [hv]
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- Expressing the selected target primitive in the common frame retains
its actual zero value, independently of either word presentation. -/
private theorem framed_program_zero (B : Bool → ModuleCat k) (f : Unit) :
    framedValue (S := sourceTheory) (T := targetTheory) (r₀ := sourceRule k) (r₁ := targetRule k)
      rfl B ((programs k B).total f).val =
        ModuleCat.ofHom (0 : targetInput k B →ₗ[k] B false) := by
  change ModuleCat.ofHom (0 : targetInput k B →ₗ[k] B false) ≫ 𝟙 (B false) = _
  exact Category.comp_id _

/-- The factorization of the selected primitive is proved as one typed
module calculation before constructing the whole descent record. -/
private def totalDescent (B : Bool → ModuleCat k) (f : Unit) :
    WordDescent.Value (sourcePresentation k B) (targetPresentation k B)
      (framedValue (S := sourceTheory) (T := targetTheory) (r₀ := sourceRule k) (r₁ := targetRule k)
        rfl B ((programs k B).total f).val) :=
  zeroValue k _ _ _ (framed_program_zero k B f)

/-- Each selected primitive descends separately. The used binary value is
zero, and its factorization uses only the two actual word presentations. -/
def descent (B : Bool → ModuleCat k) : ProgramDescent (sourceRule k) B (programs k B) where
  frame := rfl
  total f := totalDescent k B f
  quantity name := nomatch name
  relation name := nomatch name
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

/-- The actual source zero primitive equals the independently descended zero value. -/
private def agreement (B : Bool → ModuleCat k) : PrimitiveDiagramAgreement (sourceRule k)
    (PrimitiveDiagram.reindex (sourceRule k) (funext (fun _ => rfl))
      (primitiveAt (sourceRule k) ((pull k).obj B))) (descent k B).diagram where
  total _ := rfl
  relation name := nomatch name
  domain name := nomatch name
  partialValue name := nomatch name
  quantity name := nomatch name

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
def data : RealizedInterpretationData.{0,0,1,1,1,0,1,0,0,0} (sh := shared) (reduct k [false, true])
    (reduct k [false, false]) (pull k) interpretation where
  carrier _ _ := rfl
  pull_map := pull_map k
  reference := reference k
  programs := programs k
  descent := descent k
  agreement := agreement k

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
    Nonempty (RealizedInterpretationData.{0,0,1,1,1,0,1,0,0,0} (sh := shared) (reduct k [false, true])
      (reduct k [false, false]) (pull k) interpretation) ∧
      ¬ Nonempty (SupportedInputComparison (sourceRule k) (targetRule k) interpretation.onSort) :=
  ⟨⟨data k⟩, not_supported_inputComparison k⟩

end

end SHIGURE.SemanticChanges.UsedProfileDescentExamples
