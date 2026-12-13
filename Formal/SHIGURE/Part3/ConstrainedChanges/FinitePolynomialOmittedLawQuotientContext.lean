import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialOmittedLawQuotientOriginal
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialOmittedLawQuotientStructuralSupport

/-! # The actual cyclic indexed context with a single omitted Law -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- One vertex suffices, as the obstruction is already visible in its index theory. -/
inductive Vertex
  | point
  deriving Fintype, DecidableEq

/-- The finite diagram has no graph generators or named parallel paths. -/
def shape : FiniteDiagramPresentation.{0} where
  Vertex := Vertex
  quiver := ⟨fun _ _ => Empty⟩
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ _ : Vertex, Σ _ : Vertex, Empty)
    infer_instance
  RelationName := Empty
  relationFinite := inferInstance
  source r := nomatch r
  target r := nomatch r
  left r := nomatch r
  right r := nomatch r

/-- The literal polynomial input adds only the actual collapse equation
to the existing signature. Prescribed rank zero admits the original Law. -/
def spec : PolynomialDiagramSpec ℤ where
  shape := shape
  signature _ := signature
  sortFinite _ := inferInstanceAs (Finite Unit)
  totalFinite _ := inferInstanceAs (Finite Bool)
  quantityFinite _ := inferInstanceAs (Finite PEmpty.{1})
  relationEmpty _ := inferInstanceAs (IsEmpty PEmpty)
  partialEmpty _ := inferInstanceAs (IsEmpty PEmpty)
  LawName _ := Unit
  lawFinite _ := inferInstance
  equation _ _ := equation
  rank _ _ := 0
  degree _ := ⟨fun _ => 0, fun q => nomatch q⟩
  interpretation e := nomatch e.2.2
  relationTyping r := nomatch r
  sharedSorts e := nomatch e.2.2
  sharedRanks e := nomatch e.2.2
  FixedBlock := Empty
  fixedBlockFinite := inferInstance
  fixedVertex b := nomatch b
  fixedSignature b := nomatch b
  fixedNames b := nomatch b
  fixedRank b := nomatch b
  fixedRanks b := nomatch b
  fixedData b := nomatch b
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark b := nomatch b
  Parameter := Empty
  parameterFinite := inferInstance
  parameterVertex p := nomatch p
  parameterSort p := nomatch p
  EquationName := Empty
  equationFinite := inferInstance
  UnitName := Empty
  unitFinite := inferInstance
  extraEquation n := nomatch n
  unitValue n := nomatch n

/-- The original declaration presentation names the sole collapse Law. -/
abbrev presentation := diagramPresentation spec Vertex.point

/-- Retain both constant names and the single sort, omitting just the Law. -/
def keep : DeclarationContext presentation where
  declarations := {d | ∀ l, d ≠ Declaration.law l}
  closed := by
    intro d hd e he
    cases d with
    | sort s => rw [Declaration.sort_dependencies] at he; exact (Set.notMem_empty _ he).elim
    | total b =>
      rw [Declaration.total_dependencies, Declaration.sorts_eq_image] at he
      rcases he with ⟨s, _, rfl⟩
      intro l impossible
      cases impossible
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
    | law l => exact (hd l rfl).elim

/-- Properness test for Construction 7.5. Excluding the collapse Law removes the equation that
identified the two constants in the original quotient. -/
theorem collapseLaw_omitted : Declaration.law () ∉ keep.declarations :=
  fun h => h () rfl

/-- Support lemma for Construction 7.5. The exclusion concerns only a Law, so both constant names
can be used to test the restricted translations. -/
theorem total_kept (b : Bool) : Declaration.total b ∈ keep.declarations :=
  fun _ different => by cases different

/-- Typing lemma for Construction 7.5. Retaining the common output sort makes both nullary terms
available in the smaller signature. -/
theorem sort_kept (s : signature.SortType) : Declaration.sort s ∈ keep.declarations :=
  fun _ different => by cases different

/-- A sequent body retains its primitive declarations independently of
whether that sequent has a retained name. -/
private theorem body_kept (law : Law presentation.signature) :
    Declaration.lawBody (P := presentation) law ⊆ keep.declarations := by
  intro d hd l same
  subst d
  exact Declaration.law_notMem_lawBody l law hd

/-- Written formula supports contain no required-Law names. -/
theorem formula_kept {Γ : List signature.SortType} (p : Formula signature Γ) :
    Declaration.formulaSupport (P := presentation) p ⊆ keep.declarations :=
  (Declaration.formulaSupport_conclusion_subset_lawBody ⟨Γ, .truth, p⟩).trans (body_kept _)

/-- Relabeling a law-free derivation at the original diagram presentation
retains every one of its original primitive graph and logical nodes. -/
theorem empty_derivation_kept {Γ : List signature.SortType} {p q : Formula signature Γ}
    (d : Derivation signature.emptyTheory p q) :
    Declaration.derivation (P := presentation)
      (diagramDerivation (P := spec) Vertex.point (emptyToOriginal d)) ⊆ keep.declarations := by
  let oldLaws : Unit → Law presentation.signature := original.law
  let names : Unit → presentation.theory.LawName := diagramLawName (P := spec) Vertex.point
  have same (l : Unit) : oldLaws l = presentation.theory.law (names l) := rfl
  change Declaration.derivation (P := presentation) (reindexLawFree oldLaws names same d) ⊆
    keep.declarations
  exact reindexLawFree_supported (P := presentation) (U := keep) oldLaws names same body_kept d

/-- Both cyclic representatives retain their actual graph-only
totality trees. Their translated required Law is omitted. -/
theorem representative_kept (f : Multiplicative (ZMod 2)) :
    RepresentativeSupported (crossDiagramInterpretation (P := spec) (Q := spec)
      (a := Vertex.point) (b := Vertex.point) (representative f)) keep keep where
  sorts s _ := sort_kept s
  operations op _ := formula_kept _
  relations r := nomatch r
  domains p := nomatch p
  total b _ := empty_derivation_kept (constantEmptyTotal (permuteConstant f b))
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves l kept := by
    have omitted : Declaration.law l.val ∉ keep.declarations := fun h => h l.val rfl
    exact (omitted kept).elim

/-- Equal graphs are compared by the two original reflexive derivations. -/
private def equalGraphs {Γ : List signature.SortType} {p q : Formula signature Γ}
    (h : p = q) :
    Derivation presentation.theory p q × Derivation presentation.theory q p := by
  cases h
  exact ⟨.refl _, .refl _⟩

/-- Both reflexive trees of an actual graph equality keep only its written support. -/
private theorem equalGraphs_kept {Γ : List signature.SortType} {p q : Formula signature Γ}
    (h : p = q) :
    Declaration.derivation (P := presentation) (equalGraphs h).1 ⊆ keep.declarations ∧
      Declaration.derivation (P := presentation) (equalGraphs h).2 ⊆ keep.declarations := by
  cases h
  constructor <;>
    exact Set.union_subset (body_kept ⟨Γ, p, p⟩) (Set.empty_subset _)

/-- The original cyclic unit and composite witnesses are made from
equalities of their literal graph formulas. -/
def graphComparison {F G : Interpretation presentation.theory presentation.theory}
    (sorts : F.onSort = G.onSort)
    (graphs : ∀ o, ((sorts ▸ F.translation).operation o).graph = (G.translation.operation o).graph) :
    ComparisonWitness F G where
  sorts := sorts
  operation o := equalGraphs (graphs o)
  relation r := nomatch r
  partialDomain p := nomatch p

/-- These authored comparisons keep every original proof-tree node. -/
theorem graphComparison_kept {F G : Interpretation presentation.theory presentation.theory}
    (sorts : F.onSort = G.onSort)
    (graphs : ∀ o, ((sorts ▸ F.translation).operation o).graph = (G.translation.operation o).graph) :
    ComparisonSupported (graphComparison sorts graphs) keep keep where
  operation o _ := equalGraphs_kept (graphs o)
  relation r := nomatch r
  partialDomain p := nomatch p

/-- Nullary terms have no argument data: their constructors depend only on
the original constant name, for any given output context. -/
theorem nullaryApp_eq (b : Bool) {Γ : List signature.SortType}
    (args : ∀ {s}, Var ([] : List signature.SortType) s → Term signature Γ s) :
    Term.app (Operation.total (sig := signature) b) args = constant b := by
  unfold constant
  apply congrArg (fun f : ∀ {s}, Var ([] : List signature.SortType) s → Term signature Γ s =>
    Term.app (Operation.total (sig := signature) b) (fun {_} i => f i))
  funext s i
  exact nomatch i

/-- Primitive identity has the same nullary operation term. -/
theorem identity_constant (b : Bool) :
    (Translation.identity signature).operation (.total b) = constant b :=
  nullaryApp_eq b _

/-- Composing the actual nullary replacements applies the same cyclic
permutation. There are no argument bindings in a nullary application. -/
theorem permuteTranslation_comp (f g : Multiplicative (ZMod 2)) (b : Bool) :
    ((permuteTranslation g).comp (permuteTranslation f)).operation (.total b) =
      constant (Γ := []) (permuteConstant (g * f) b) := by
  change Term.app (Operation.total (sig := signature) (permuteConstant g (permuteConstant f b))) _ = _
  rw [permuteConstant_mul]
  exact nullaryApp_eq _ _

/-- Two arrows inhabit the actual one-object cyclic groupoid. -/
abbrev Index := SingleObj (Multiplicative (ZMod 2))

/-- Index for the quotient test of Theorem 8.6. The single object of the cyclic groupoid places the
identity and swap in one endomorphism set. -/
abbrev indexPoint : Index := SingleObj.star _

/-- The two arrows used in the obstruction are original cyclic arrows. -/
def swapArrow : indexPoint ⟶ indexPoint := Multiplicative.ofAdd (1 : ZMod 2)

/-- Index calculation for Definition 8.5. Zero and one modulo two distinguish the translation arrows
before comparing their actions on the retained constants. -/
theorem identity_ne_swap : 𝟙 indexPoint ≠ swapArrow := by
  change (0 : ZMod 2) ≠ 1
  decide

/-- The original functor is constant because the required Law identifies
the raw swap and identity at the original quotient. -/
abbrev originalIndex := constantOriginalDiagramIndex spec Index

/-- Use the same actual finite input and the very same proper context at
each object of the cyclic translation groupoid. -/
abbrev family := fun _ : Index => spec

/-- The context in the indexed path product is the actual retained context. -/
def selection (_ : Index) (v : shape.Vertex) : DeclarationContext (diagramPresentation spec v) :=
  keep

/-- The cyclic class at each vertical index arrow stores its actual
original representative, independently of its quotient class. -/
def indexedRepresentatives :
    IndexedVertexRepresentatives (indexedPathSpecs family shape)
      (indexedPathVertex family shape (fun _ => rfl)) where
  representative f := representative f.1
  unit x := graphComparison rfl (by
    intro o
    cases o with
    | total b =>
      apply congrArg Term.graph
      change constant (Γ := []) (permuteConstant 1 b) = (Translation.identity signature).operation (.total b)
      rw [permuteConstant_one, identity_constant]
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q)
  composition f g := graphComparison rfl (by
    intro o
    cases o with
    | total b =>
      apply congrArg Term.graph
      exact (permuteTranslation_comp f.1 g.1 b).symm
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q)

/-- The cyclic indexed choices preserve every required support of their
actual representatives, units and composites. -/
def indexedRepresentatives_kept : indexedRepresentatives.chosen.Closed
    (indexedPathContexts family shape (fun _ => rfl) selection) where
  representative {i j} f := by
    rcases i with ⟨i, a⟩
    rcases j with ⟨j, b⟩
    cases a
    cases b
    exact representative_kept f.1
  unit x := by
    rcases x with ⟨i, a⟩
    cases a
    exact graphComparison_kept _ _
  composition {i j k} f g := by
    rcases i with ⟨i, a⟩
    rcases j with ⟨j, b⟩
    rcases k with ⟨k, c⟩
    cases a
    cases b
    cases c
    exact graphComparison_kept _ _
  identificationLeft a := nomatch a
  identificationRight a := nomatch a
  identification a := nomatch a

/-- The full original indexed context input is assembled from the
explicit cyclic representatives and their original supported trees. -/
def contextInput : IndexedContextInput family shape (fun _ => rfl) originalIndex selection where
  representatives := indexedRepresentatives
  supported := indexedRepresentatives_kept
  index_base f v := by
    cases v
    apply ObjectProperty.hom_ext
    exact representative_class f
  edge_tree _ e := nomatch e.2.2
  sharedSource_names _ _ p := nomatch p.1.val.2.2
  sharedTarget_names _ _ p := nomatch p.1.val.2.2
  parameter_names _ _ p := nomatch p.val

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient
