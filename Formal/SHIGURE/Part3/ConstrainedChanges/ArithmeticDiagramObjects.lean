import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagram

/-! # The finite chart keeps exactly the diagrams satisfying the original vertex Laws -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)

/-- Extend the list of equations without changing the raw model data. -/
def packData (D : NaturalDiagramData P R) : NaturalDiagramData L.compile R :=
  ⟨D.models, D.bounds, D.edge, D.shared, D.parameters⟩

/-- Each of the three kinds of coordinates is read from the same entry. -/
theorem pack_coordinates (D : NaturalDiagramData P R) :
    (L.packData D).coordinates = D.coordinates := by
  funext c
  rcases c with ⟨v, c⟩ | (⟨e, s, i, j⟩ | ⟨p, i⟩) <;> rfl

/-- View the same raw model data with just the original equations. -/
def forgetData (D : NaturalDiagramData L.compile R) : NaturalDiagramData P R :=
  ⟨D.models, D.bounds, D.edge, D.shared, D.parameters⟩

/-- Forgetting imposes no change on the readout either. -/
theorem forget_coordinates (D : NaturalDiagramData L.compile R) :
    (L.forgetData D).coordinates = D.coordinates :=
  (L.pack_coordinates (L.forgetData D)).symm

variable [Algebra k R]

/-- Impose the finite equations on an independently specified semantic diagram. -/
def pack (D : SemanticDiagram P R) (h : L.Holds D) : SemanticDiagram L.compile R where
  toNaturalDiagramData := L.packData D.toNaturalDiagramData
  relations := D.relations
  fixed := D.fixed
  equations := by
    rw [L.pack_coordinates]
    exact (L.compile_iff D.toNaturalDiagramData.readout).mpr
      ⟨D.equations, (L.holds_iff D).mp h⟩
  units := by rw [L.pack_coordinates]; exact D.units

/-- Only the extra equations are forgotten. No paths, parameters or model maps change. -/
def forget (D : SemanticDiagram L.compile R) : SemanticDiagram P R where
  toNaturalDiagramData := L.forgetData D.toNaturalDiagramData
  relations := D.relations
  fixed := D.fixed
  equations a := by rw [L.forget_coordinates]; exact D.equations (.inl a)
  units := by rw [L.forget_coordinates]; exact D.units

/-- Each finite chart object satisfies the original Law on arbitrary test algebras. -/
theorem forget_holds (D : SemanticDiagram L.compile R) : L.Holds (L.forget D) := by
  apply (L.holds_iff _).mpr
  refine ((L.compile_iff (L.forget D).toNaturalDiagramData.readout).mp ?_).2
  change ∀ a, aeval (L.forgetData D.toNaturalDiagramData).coordinates
    (L.compile.extraEquation a) = 0
  rw [L.forget_coordinates]
  exact D.equations

/-- The semantic objects agree before any choice of bases for comparison. -/
def objects : SemanticDiagram L.compile R ≃ {D : SemanticDiagram P R // L.Holds D} where
  toFun D := ⟨L.forget D, L.forget_holds D⟩
  invFun D := L.pack D.val D.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every point of the affine chart gives an independent original model and conversely. -/
def ringPoints : (L.compile.chart.CoordinateRing →ₐ[k] R) ≃
    {D : SemanticDiagram P R // L.Holds D} :=
  L.compile.ringPointSemanticEquiv.trans L.objects

end SHIGURE.ConstrainedChanges.DiagramLaws
