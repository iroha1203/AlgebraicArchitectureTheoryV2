import Formal.SHIGURE.Part3.SemanticChanges.SelectedOriginalPrograms
import Formal.SHIGURE.Part3.SemanticChanges.OriginalStageEquations

/-!
# A chosen interpretation evaluated on its original source inputs

Setting 7.1 identifies the structure of the model pullback with the evaluation
of the written translation. The five computations below come from the fixed
target-model operations and the input correspondence at the sort map. Their
six equations are tested on arbitrary independently referenced endpoints.
-/

open CategoryTheory

universe u v w t₀ t₁ h d k cv cp ch cl cx

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

open PrimitiveComparisonSquares SharedPullback

variable {S T : Theory.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁}
variable {sh : SharedSignature S.signature T.signature} {N : Type k}
variable {rk : StructureRule.{u,v,w,k,h,d} sh.signature C N}
variable {DL : SupportedInputComparison rk r₀ sh.left.onSort}
variable {DR : SupportedInputComparison rk r₁ sh.right.onSort}
variable (L : NamedPrimitiveReduct.Realization r₀ rk sh.left DL)
variable (R : NamedPrimitiveReduct.Realization r₁ rk sh.right DR)
variable (P : r₁.Category ⥤ r₀.Category)

/-- Model and reference data of Setting 7.1 for the literal selected representative.
The mode already fixes its constructor operations and the source contexts. -/
structure RealizedInterpretationData (i : Interpretation S T)
    (operations : (B : O₁) → OriginalProgram.Algebra.{u,v,w,t₁,h,d,cv,cp,ch,cl,cx} r₁ B)
    (sourceContexts : (B : O₁) → SelectedOriginal.Contexts i.onSort B
      (DR.sameFrame.trans DL.sameFrame.symm) (operations B)) where
  carrier : PullbackCarrierIdentification r₀ r₁ P i.onSort
  pull_map : PullbackCarrierMapLaw r₀ r₁ P i.onSort carrier
  reference : SharedPullback L R carrier
  formed (B : O₁) : SelectedOriginal.Formed i (sourceContexts B)
  guards (B : O₁) (p : S.signature.Partial) : (formed B).stages.guard p = ((formed B).stages.partialOp p).domain
  computes (B : O₁) : (formed B).stages.Computes
    (PrimitiveDiagram.reindex r₀ (funext (carrier B)) (primitiveAt r₀ (P.obj B)))

namespace RealizedInterpretationData

variable {L R P} {i : Interpretation S T} {operations : (B : O₁) → OriginalProgram.Algebra.{u,v,w,t₁,h,d,cv,cp,ch,cl,cx} r₁ B}
variable {sourceContexts : (B : O₁) → SelectedOriginal.Contexts i.onSort B
  (DR.sameFrame.trans DL.sameFrame.symm) (operations B)}
variable (I : RealizedInterpretationData L R P i operations sourceContexts)

/-- The five observations of the original written programs in their common context. -/
abbrev stages (B : O₁) := (I.formed B).stages

/-- The pullback model displays the already computed graphs and sieves. This
supplies existence of presentations for comparison with the diagram formulation. -/
private theorem admitsPresentation {X : S.signature.SortType → C} {v : PrimitiveStageData r₀ X}
    {A : PrimitiveDiagram r₀ X} (c : v.Computes A) (g : ∀ p, v.guard p = (v.partialOp p).domain) :
    Nonempty v.Presentations := by
  refine ⟨{
    total := fun f => ⟨A.total f, c.total f⟩
    quantity := fun q => ⟨A.quantity q, c.quantity q⟩
    relation := fun j => ⟨A.relation j, (c.relation j _).mpr ⟨𝟙 _, Category.id_comp _⟩,
      fun x hx => (c.relation j x).mp hx⟩
    guard := fun p => ⟨A.domain p, (c.guard_iff p (g p) _).mpr ⟨𝟙 _, Category.id_comp _⟩,
      fun x hx => (c.guard_iff p (g p) x).mp hx⟩
    forward := fun p => le_of_eq (g p)
    backward := fun p => le_of_eq (g p).symm }⟩

/-- Display the original stage computations as a primitive diagram. -/
noncomputable def target (B : O₁) : PrimitiveDiagram r₀ (r₁.carrier B ∘ i.onSort) :=
  (I.stages B).diagram (Classical.choice (admitsPresentation (I.computes B) (I.guards B)))

/-- Each displayed primitive has the graph or sieve read from the translation. -/
theorem target_computes (B : O₁) : (I.stages B).Computes (I.target B) :=
  (I.stages B).diagram_computes _

/-- Both displays read the same original partial graph, including its value on its actual guard. -/
noncomputable def agreement (B : O₁) :
    PrimitiveDiagramAgreement r₀
      (PrimitiveDiagram.reindex r₀ (funext (I.carrier B)) (primitiveAt r₀ (P.obj B))) (I.target B) :=
  (I.stages B).compareDiagrams (I.computes B) (I.target_computes B)

/-- Independent variable assignments satisfying the six equations of the original expressions. -/
abbrev Symbols {M : rk.Category} (A : ReferencedPrimitiveModel L.reduct M)
    (B : ReferencedPrimitiveModel R.reduct M) :=
  {H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (i.onSort s.val) //
    (I.stages B.endpoint).SixEquations (primitiveAt r₀ A.endpoint) (I.reference.components A B H)
      sh.left.onSort (I.reference.fixedValue A B)}

/-- A displayed diagram gives the identical variable assignment and its diagram equations. -/
noncomputable def displaySymbols {M : rk.Category} (A : ReferencedPrimitiveModel L.reduct M)
    (B : ReferencedPrimitiveModel R.reduct M) :
    I.Symbols A B ≃ {H // I.reference.SixEquations I.target A B H} :=
  Equiv.subtypeEquivRight fun H => I.reference.stageSixEquations_iff I.target A B H
    (I.stages B.endpoint) (I.target_computes B.endpoint) (I.guards B.endpoint)

/-- Every independently referenced model map is classified by the original six equations. -/
noncomputable abbrev allHomEquiv {M : rk.Category} (A : ReferencedPrimitiveModel L.reduct M)
    (B : ReferencedPrimitiveModel R.reduct M) :=
  (I.displaySymbols A B).trans (strictHomEquiv I.reference I.target I.agreement A B)

/-- Invertible endpoint maps commuting with the given original variable assignments. -/
noncomputable abbrev rawHomEquiv {M : rk.Category} {A A' : ReferencedPrimitiveModel L.reduct M}
    {B B' : ReferencedPrimitiveModel R.reduct M} (H : I.Symbols A B) (H' : I.Symbols A' B') :=
  comparisonHomEquiv I.reference I.target I.agreement I.pull_map (I.displaySymbols A B H) (I.displaySymbols A' B' H')

/-- The displayed realization of the fixed-interpretation readout is an equivalence. -/
theorem readout_equivalence (M : rk.Category) :
    (readout I.reference I.target I.agreement M).IsEquivalence :=
  readout_isEquivalence I.reference I.target I.agreement M

end RealizedInterpretationData

end SHIGURE.SemanticChanges.CanonicalPrimitive
