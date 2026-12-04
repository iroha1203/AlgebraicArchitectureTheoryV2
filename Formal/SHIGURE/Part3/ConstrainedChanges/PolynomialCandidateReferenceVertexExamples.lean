import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation

/-! # An isolated fixed reference vertex with one nullary operation over ℤ -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.ReferenceVertexExamples
open MvPolynomial WrittenDiagram
open SHIGURE.SemanticChanges

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 0
  input _ := Fin.elim0
  output _ := 0
  degree _ := 0
  kind _ := false
  inputAt _ _ _ i := i.elim0
  outputAt _ _ h := h
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 0
  source := Fin.elim0
  target := Fin.elim0
  onSort g := g.elim0
  onShared g := g.elim0
  fixedVertex _ := True
  fixedGenerator g := g.elim0
  fixedSource g := g.elim0
  fixedTarget g := g.elim0
  parameterCount := 0

private abbrev L : VertexSignatures.Declarations V ℤ where
  translation i := i.1.elim0
  strict p := p.property.elim
  referenceValue _ _ := 1
  referenceArrow i := i.1.val.elim0
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 0
  scalarLaw := Fin.elim0
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private abbrev c := RingHom.id ℤ

private def record (u a : ℤ) : SyntaxData V.signature ℤ where
  primitive _ _ := C u
  edge _ _ _ := 0
  frame _ _ _ := a
  frameInverse _ _ _ := a
  parameter := Fin.elim0

private theorem applyFrame (u a : ℤ) (f : Fin V.signature.fixedCount)
    (T : Type) [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    (((record u a).evaluate.frame f).run x) j = algebraMap ℤ T a * x j := by
  change ((show Matrix (Fin 1) (Fin 1) ℤ from fun _ _ => a).map (algebraMap ℤ T)).mulVec x j = _
  rw [show j = 0 from Subsingleton.elim _ _]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply]

private theorem reference_iff (u a : ℤ) (i : V.ReferenceIndex) :
    (V.referencePrimitive L.referenceValue i).Holds c (record u a).evaluate ↔ a * u = 1 := by
  have atAlgebra (T : Type) [CommRing T] [Algebra ℤ T] (x : V.signature.InputCoordinate i.2.val → T)
      (j : Fin 1) :
      ((V.referencePrimitive L.referenceValue i).output.natural (record u a).evaluate).run
        (fun l => ((record u a).evaluate.primitive i.2.val l).run x) j = algebraMap ℤ T (a * u) := by
    let f := (V.referencePrimitive L.referenceValue i).output
    change (((record u a).evaluate.frame f.val).run (fun _ => aeval x (C u))) j = _
    rw [applyFrame]
    simp only [aeval_C, map_mul]
  constructor
  · intro h
    have value := congrFun (h ℤ (fun i => i.1.elim0)) (0 : Fin 1)
    rw [atAlgebra] at value
    simpa [L, VertexSignatures.referencePrimitive] using value
  · intro h T _ _ x
    funext j
    rw [atAlgebra, h, map_one]
    simp [VertexSignatures.referencePrimitive]

/-- The reference constant is one. The candidate constant and both frame matrices
are minus one, and the full generated presentation accepts the candidate. -/
theorem sign_frame_accepted : SemanticAdmissible L.presentation c (record (-1) (-1)).evaluate := by
  apply (L.semantic_iff c _).mpr
  refine ⟨⟨?_,⟨fun i => i.elim0,fun i => i.1.elim0⟩,fun i => i.1.elim0,
    fun f => f.property.elim,?_,fun i => i.1.val.elim0,
    ⟨fun i => (reference_iff _ _ i).mpr (by decide),fun i => i.val.1.elim0,fun a => a.property.elim⟩,
    fun i => i.elim0, NativeTyping.Source.empty_holds c _, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.2.val.elim0⟩,fun i => i.elim0,fun i => i.elim0⟩
  · rw [coefficients_evaluate]
    intro f j ν hν
    have hempty : IsEmpty (V.signature.InputCoordinate f) := ⟨fun i => i.1.elim0⟩
    letI := hempty
    have equal : ν = 0 := Subsingleton.elim _ _
    simp [equal] at hν
  · intro T _ _ f x
    have twice : ((record (-1) (-1)).evaluate.frame f).run
        (((record (-1) (-1)).evaluate.frame f).run x) = x := by
      funext j
      rw [applyFrame, applyFrame]
      simp
    exact ⟨twice,twice⟩

/-- The identity frame and the zero nullary operation violate the generated
reference equation even though both frame products are identities. -/
theorem zero_identity_frame_rejected : ¬ SemanticAdmissible L.presentation c (record 0 1).evaluate := by
  intro h
  let i : V.ReferenceIndex := ⟨⟨0, trivial⟩,⟨0,rfl⟩⟩
  have bad := (reference_iff 0 1 i).mp (((L.semantic_iff c _).mp h).1.referenceAndShared.1 i)
  exact (by decide : ¬ ((1 : ℤ) * 0 = 1)) bad

end SHIGURE.ConstrainedChanges.PolynomialCandidates.ReferenceVertexExamples
