import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafCoordinates
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafTest

/-! # Testing an arithmetic Law on a free affine chart

Affine opens of the test scheme detect the equality of section values.
The chosen frame then identifies the inputs of each algebra test with
the assignments of the independent natural structure.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialStructure

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [IsAffine X] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] (A : SheafPolynomialStructure X sig)
  (c : k →+* Γ(X, ⊤)) {Δ : List sig.SortType} {s : sig.SortType}

/-- Over an affine base every scheme test of an arithmetic Law is detected
by the algebra tests, even before choosing a frame for the carriers. -/
theorem satisfiesLaw_iff_algebraTests (L : PolynomialLaw k sig Δ s) :
    A.SatisfiesLaw c L ↔ ∀ (S : Type u) [CommRing S] [Algebra Γ(X, ⊤) S],
      (A.arithmetic c (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).Satisfies L := by
  constructor
  · intro h S _ _
    exact h _ _
  · intro h T g x
    apply modulePoint_eq_of_affine_pullbacks g (A.carrier s)
    intro V
    rw [A.arithmetic_test c g V.property.fromSpec L.left x,
      A.arithmetic_test c g V.property.fromSpec L.right x]
    let inside : V.1 ≤ g ⁻¹ᵁ (⊤ : X.Opens) := by simp
    letI : Algebra Γ(X, ⊤) Γ(T, V.1) := (g.appLE ⊤ V.1 inside).hom.toAlgebra
    have test : sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ Γ(T, V.1) =
        V.property.fromSpec ≫ g :=
      IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top X) V.property inside
    have localLaw := h Γ(T, V.1)
    rw [test] at localLaw
    exact localLaw _

variable (rank : sig.SortType → ℕ) (d : PrimitiveDegreeBounds sig)
  (bounded : A.HasDegreeBounds d.toSheaf)
  (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.carrier s)

/-- Actual framed assignments detect and realize every assignment in the extracted
natural structure over every algebra of the same chart. -/
theorem chart_satisfiesLaw_iff_algebraTests (L : PolynomialLaw k sig Δ s) :
    (A.toChartNaturalStructure rank d bounded frame).satisfiesLaw c L ↔
      ∀ (S : Type u) [CommRing S] [Algebra Γ(X, ⊤) S],
        (A.arithmetic c (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).Satisfies L := by
  constructor
  · intro h S _ _ x
    have inj : Function.Injective ((A.freeChartTestStructureMap rank d bounded frame S).onSort s) :=
      (freeChartCarrierPointEquiv rank A.carrier frame S s).injective
    apply inj
    rw [A.arithmetic_freeChart c rank d bounded frame S x L.left,
      A.arithmetic_freeChart c rank d bounded frame S x L.right]
    exact h S _
  · intro h S _ _ y
    let f := A.freeChartTestStructureMap rank d bounded frame S
    have hf : ∀ t, Function.Bijective (f.onSort t) :=
      fun t => (freeChartCarrierPointEquiv rank A.carrier frame S t).bijective
    have he := congrArg (f.onSort s) (h S (y.map (f.inverseFamily hf)))
    rw [A.arithmetic_freeChart c rank d bounded frame S,
      A.arithmetic_freeChart c rank d bounded frame S, f.map_inverseFamily_forward hf] at he
    exact he

/-- A free frame identifies the original all-scheme Law with the independent
all-algebra Law of Proposition 7.9, with its original coefficient map. -/
theorem satisfiesLaw_iff_freeChart (L : PolynomialLaw k sig Δ s) :
    A.SatisfiesLaw c L ↔ (A.toChartNaturalStructure rank d bounded frame).satisfiesLaw c L :=
  (A.satisfiesLaw_iff_algebraTests c L).trans
    (A.chart_satisfiesLaw_iff_algebraTests c rank d bounded frame L).symm

end SHIGURE.PolynomialRealizations.SheafPolynomialStructure
