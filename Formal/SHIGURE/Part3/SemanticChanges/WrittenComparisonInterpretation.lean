import Formal.SHIGURE.Part3.SemanticChanges.WrittenComparisonEquations

/-!
# Mixed interpretations of a selected rule translation

The realization supplies the syntax of permitted representatives, its
target interpreter, and Setting 7.1's primitive agreement. The selected
representative determines every replacement expression. Interpreting the
new symbols over two independent endpoints imposes the six equations on
these expressions. Their proved equivalence to preservation supplies the
strict Hom and groupoid readouts of Theorem 7.6.
-/

open CategoryTheory

universe u v w t₀ t₁ h d l z

namespace SHIGURE.SemanticChanges

/-- The admitted representative type and its syntax projections for a
pair of endpoint signatures in the fixed mode. -/
structure RuleTranslationSyntax (S T : Signature.{u}) (L : PrimitiveProgramLanguage.{u,l} T) where
  /-- The mode's actual permitted interpretations, including their admissibility data. -/
  Representative : Type z
  /-- The sort map written in this representative. -/
  onSort : Representative → S.SortType → T.SortType
  /-- Extract its written primitive replacements in the target program language. -/
  programs (i : Representative) : WrittenPrimitivePrograms L (onSort i)

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable (r₀ : StructureRule.{u,v,w,t₀,h,d} S C O₀) (r₁ : StructureRule.{u,v,w,t₁,h,d} T C O₁)
variable (P : r₁.Category ⥤ r₀.Category) (σ : S.SortType → T.SortType) (sh : SharedSignature S T)
variable (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ)
variable {L : PrimitiveProgramLanguage.{u,l} T} (E : TargetProgramEvaluation r₁ L)
variable (syntaxData : RuleTranslationSyntax.{u,l,z} S T L)

/-- Read the actual syntax at the named sort map of its theory arrow. -/
def RuleTranslationSyntax.programsAt (i : syntaxData.Representative) {g : S.SortType → T.SortType}
    (same : syntaxData.onSort i = g) : WrittenPrimitivePrograms L g :=
  same ▸ syntaxData.programs i

/-- Setting 7.1 at one permitted theory arrow. Primitive agreement refers
to the selected representative through its syntax projections. -/
structure WrittenRuleInterpretation where
  representative : syntaxData.Representative
  sort_eq : syntaxData.onSort representative = σ
  fixesSorts : sh.FixesSorts σ
  namedFixed : NamedFixedCarrierAgreement r₀ r₁ sh
  inputs : WrittenInputComparison r₀ r₁ σ
  agreement : PrimitivePullbackAgreement (r₀ := r₀) (r₁ := r₁) (L := L) (σ := σ) (D := inputs)
    E P carrierEq (syntaxData.programsAt representative sort_eq)

namespace WrittenRuleInterpretation

variable {r₀ r₁ P σ sh carrierEq E syntaxData}
variable (I : WrittenRuleInterpretation r₀ r₁ P σ sh carrierEq E syntaxData)

/-- The replacement programs of the chosen representative at the actual sort map. -/
abbrev programs := syntaxData.programsAt I.representative I.sort_eq

/-- The fixed endpoint components derived from equal shared names. -/
def fixed : ReindexedFixedAgreement r₀ r₁ σ sh :=
  writtenFixedAgreement r₀ r₁ σ sh I.fixesSorts I.namedFixed

/-- Independent comparison-symbol values subject to the six evaluated
equations, for the indicated pair of model objects. -/
abbrev StrictSymbols (A : r₀.Category) (B : r₁.Category) :=
  {H : ∀ s : sh.VariableSort, r₀.carrier A s.val ⟶ r₁.carrier B (σ s.val) //
    WrittenComparisonEquations r₀ r₁ σ sh I.fixesSorts I.namedFixed I.inputs E I.programs ⟨A,B,H⟩}

/-- Identify the independent written equations with the pullback primitive
condition on the same components. -/
theorem equations_iff (x : ReindexedSymbolData r₀ r₁ σ sh) :
    WrittenComparisonEquations r₀ r₁ σ sh I.fixesSorts I.namedFixed I.inputs E I.programs x ↔
      ReindexedComparisonEquations r₀ r₁ P σ sh carrierEq I.fixed x :=
  writtenComparisonEquations_iff_preserves r₀ r₁ σ sh I.fixesSorts I.namedFixed I.inputs E I.programs
    P carrierEq I.agreement x

/-- Recover exactly the semantic maps having the prescribed fixed identities. -/
noncomputable def strictFiberEquiv (A : r₀.Category) (B : r₁.Category) :
    I.StrictSymbols A B ≃ {h : A ⟶ P.obj B // FixesReindexedShared r₀ r₁ P σ sh carrierEq I.fixed h} :=
  (Equiv.subtypeEquivRight (fun H => I.equations_iff ⟨A,B,H⟩)).trans
    (reindexedStrictFiberEquiv r₀ r₁ P σ sh carrierEq I.fixed A B)

/-- At fixed endpoints the original model-map condition yields the full
Hom set, including noninvertible maps. -/
noncomputable def allHomEquiv (fixedMaps : EndpointMapsFixShared r₀ sh) (A : r₀.Category) (B : r₁.Category) :
    I.StrictSymbols A B ≃ (A ⟶ P.obj B) :=
  (I.strictFiberEquiv A B).trans (Equiv.subtypeUnivEquiv fun g s hs => by
    obtain ⟨_, he⟩ := fixedMaps g s hs
    exact he)

/-- The source and target of a written mixed interpretation vary independently. -/
abbrev Mixed :=
  {x : ReindexedSymbolData r₀ r₁ σ sh //
    WrittenComparisonEquations r₀ r₁ σ sh I.fixesSorts I.namedFixed I.inputs E I.programs x}

/-- Read independent symbols as all the components of an actual preserving arrow. -/
noncomputable def readMixed (x : I.Mixed) : MixedInterpretation r₀ P :=
  readReindexedMixed r₀ r₁ P σ sh carrierEq I.fixed ⟨x.val, (I.equations_iff x.val).mp x.property⟩

/-- The groupoid of written symbols and invertible commuting endpoint squares. -/
abbrev Comparisons := InducedCategory (Core (Comma (𝟭 r₀.Category) P))
  (fun x : I.Mixed => (⟨mixedComma r₀ P (I.readMixed x)⟩ : Core _))

/-- The readout of the actual selected programs and Construction 7.5's symbols. -/
noncomputable def readout : I.Comparisons ⥤ Core (Comma (𝟭 r₀.Category) P) := inducedFunctor _

/-- The strict Hom calculation reconstructs every comma object; the induced
category already includes every invertible comparison square. -/
theorem readout_isEquivalence (fixedMaps : EndpointMapsFixShared r₀ sh) : I.readout.IsEquivalence := by
  refine { faithful := (fullyFaithfulInducedFunctor _).faithful,
           full := (fullyFaithfulInducedFunctor _).full, essSurj := I.readout.essSurj_of_surj ?_ }
  rintro ⟨⟨A, B, h⟩⟩
  let e := I.allHomEquiv fixedMaps A B
  let H := e.symm h
  refine ⟨⟨⟨A, B, H.val⟩, H.property⟩, ?_⟩
  exact congrArg (fun g : A ⟶ P.obj B => (⟨⟨A, B, g⟩⟩ : Core (Comma (𝟭 r₀.Category) P)))
    (e.apply_symm_apply h)

end WrittenRuleInterpretation

end SHIGURE.SemanticChanges
