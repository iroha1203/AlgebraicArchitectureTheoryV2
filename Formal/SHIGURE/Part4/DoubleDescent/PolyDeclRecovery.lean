import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclRules
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoExample
import Formal.SHIGURE.Part2.Schemes.ConstantRankExamples

/-! # The rank test and recovery of a noninvertible linear family -/

noncomputable section
namespace SHIGURE.PolyDecl.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
  PolynomialRealizations DeclFields SheafPolynomialQuadraticExamples
  SymmetricSheafDegreeExamples SchemeDescent.Examples

/-- State, parameter and observation, retaining the total operations and quantity. -/
def presentation : PrimitivePresentation where
  signature := ActualModelExamples.signature
  laws := ⟨Empty, Empty.elim, Empty.elim⟩
  derived i := nomatch i

/-- The three-sort example has only total primitives. -/
instance noRelations : IsEmpty presentation.signature.Rel := ⟨fun r => nomatch r⟩

/-- Each quantity and operation has a value on every input. -/
instance noPartial : IsEmpty presentation.signature.Partial := ⟨fun p => nomatch p⟩

/-- A rational line on the state declaration. -/
def states : Family (Bundle (Spec (CommRingCat.of ℚ))) (scope (P := presentation) (.sort .state)) :=
  fun _ _ => ⟨_, finiteFreeAffine_isFiniteLocallyFree (CommRingCat.of ℚ) 1⟩

/-- Changing only the specified rank can exclude a carrier. -/
theorem rank_contrast :
    Nonempty ((rank _ (P := presentation) .state 1).Value states) ∧
    ¬ Nonempty ((rank _ (P := presentation) .state 0).Value states) := by
  rw [nonempty_rank_iff, nonempty_rank_iff]
  exact ⟨finiteFreeAffine_isFiniteLocallyFreeOfRank _ _, rationalRankOne_not_rankZero⟩

/-- The same rank and degree profile as the polynomial zero model of Chapter 7. -/
abbrev fields := rules base presentation (fun _ => 1) SheafPolynomialBasicExamples.zeroBounds

/-- The zero operations, including the nullary parameter and the quantity. -/
def data : DeclFields.Model fields (DeclarationContext.full presentation) where
  carrier _ _ := ⟨line, line_finiteLocallyFree⟩
  value d _ := by
    cases d with
    | sort s => exact ⟨SheafPolynomialBasicExamples.zeroStructure_rank base s⟩
    | total f => exact ⟨zeroNaturalMap _ _, zero_hasDegreeLE_zero _ _⟩
    | quantity q => exact ⟨zeroNaturalMap _ _, zero_hasDegreeLE_zero _ _⟩
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | law l => exact nomatch l

/-- Arbitrary linear maps carry zero values to zero in every test. -/
private theorem zero_square {I J : base.Modules} (f : I ⟶ J) (g : line ⟶ line) :
    Square (n := 0) ⟨zeroNaturalMap I line, zero_hasDegreeLE_zero _ _⟩
      ⟨zeroNaturalMap J line, zero_hasDegreeLE_zero _ _⟩ f g := by
  intro T p x
  exact zero_comp

/-- Zero linear maps on all carriers preserve all the primitive interpretations. -/
def collapse : data ⟶ data where
  app _ _ := ObjectProperty.homMk (0 : line ⟶ line)
  pres d _ := by
    cases d with
    | sort _ => trivial
    | total f => exact zero_square _ _
    | quantity q => exact zero_square _ _
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | law l => exact nomatch l

/-- Every declaration cover recovers the collapse, which cannot be inverted. -/
theorem recovered (K : DeclarationCover (DeclarationContext.full presentation)) :
    assemble fields K ((comparison fields K).map collapse) = collapse ∧ ¬ IsIso collapse := by
  constructor
  · apply (comparison fields K).map_injective
    apply Inclusion.Data.ext
    intro i
    exact assemble_piece _ _ _ _
  · intro h
    have e := congrArg (fun m : data ⟶ data =>
      (m.app .state (Set.mem_univ _)).hom) (IsIso.hom_inv_id collapse)
    change (0 : line ⟶ line) ≫ _ = 𝟙 line at e
    exact TensorMono.Example.nonzero (e.symm.trans zero_comp)

end SHIGURE.PolyDecl.Example
