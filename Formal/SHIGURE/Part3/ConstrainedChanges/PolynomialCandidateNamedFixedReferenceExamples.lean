import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedSource

/-! # A fixed reference without any incident generators -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NamedFixedReferenceExamples

open WrittenDiagram VertexSignatures SemanticChanges

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 0
  primitiveOwner := Fin.elim0
  arity := Fin.elim0
  input p := p.elim0
  output := Fin.elim0
  degree := Fin.elim0
  kind := Fin.elim0
  inputAt _ p := p.elim0
  outputAt _ p := p.elim0
  sharedInput p := p.elim0
  sharedOutput p := p.elim0
  generatorCount := 0
  source := Fin.elim0
  target := Fin.elim0
  onSort g := g.elim0
  onShared g := g.elim0
  fixedVertex _ := True
  fixedGenerator g := g.elim0
  fixedSource g := g.elim0
  fixedTarget g := g.elim0
  parameterCount := 1
  parameterAt _ _ := True
  coordinateFixed _ := True

private abbrev c := RingHom.id ℤ

private abbrev geometry : NamedGeometry V ℤ where
  strict p := p.val.elim0
  referenceValue i := i.2.val.elim0
  referenceParameters _ := 0
  referenceArrow i := i.1.val.elim0
  native := NativeTyping.Source.empty _ _ _ _
  nativeLawSupported i := i.elim0
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0
  fixedPaths := FixedPaths.empty _ _

private abbrev charts : LiteralAuthoredCharts geometry.native where
  declared _ := fun a => match a with
    | .inl _ => True
    | .inr _ => False
  read g := g.elim0
  assemble g := g.elim0

private abbrev S : NamedSource V ℤ where
  geometry := geometry
  charts := charts
  replacements := ⟨fun i => i.1.elim0, fun i => i.1.elim0⟩
  coordinates := CoordinateConditions.empty _ _
  namedLawCount := 0
  namedLawVertex := Fin.elim0
  namedLaw i := i.elim0

private def datum (parameter frame : ℤ) : SyntaxData V.signature ℤ where
  primitive f := (show Fin 0 from f).elim0
  edge _ := 0
  frame _ _ _ := frame
  frameInverse _ _ _ := frame
  parameter _ := parameter

private abbrev v : V.FixedVertex := ⟨0,trivial⟩
private abbrev s : V.RetainedChart v.val := ⟨⟨0,rfl⟩, V.coordinate_is_fixed 0 trivial⟩
private abbrev read : ReferenceReadIndex S.charts.declared :=
  ⟨v, s, ⟨0, Or.inr ⟨trivial, id⟩⟩⟩

/-- The fixed reference's named parameter rejects a mismatched value, even
at a vertex that never appears as the endpoint of a generator. -/
theorem isolated_reference_parameter_rejects_one :
    ¬ SemanticAdmissible S.presentation c (datum 1 1).evaluate := by
  intro h
  have e := (S.namedReferences_of_candidate c ⟨(datum 1 1).evaluate,h⟩).parameter ⟨v, ⟨0,trivial⟩⟩
  exact (by decide : (1 : ℤ) ≠ 0) e

private theorem negativeFrame_read :
    ((V.frame v s.val).natural (datum 0 (-1)).evaluate).run (S := ℤ) (fun _ => 1) (0 : Fin 1) = -1 := by
  simp only [FrameAt.natural, retypeLinear_apply, datum, SyntaxData.evaluate, NaturalLinearMap.ofMatrix,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.algebraMap_self_apply,
    mul_one]
  change (∑ _ : Fin 1, (-1 : ℤ)) = -1
  simp only [Fin.sum_univ_one]

/-- The actual authored coordinate readout rules out the sign frame at
the fixed private vertex, although that frame has a two-sided inverse. -/
theorem authored_reference_readout_rejects_negative_frame :
    ¬ SemanticAdmissible S.presentation c (datum 0 (-1)).evaluate := by
  intro h
  have e := (S.namedReferences_of_candidate c ⟨(datum 0 (-1)).evaluate,h⟩).chart.1 read ℤ (fun _ => 1)
  exact (by decide : (-1 : ℤ) ≠ 1) (negativeFrame_read.symm.trans e)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.NamedFixedReferenceExamples
