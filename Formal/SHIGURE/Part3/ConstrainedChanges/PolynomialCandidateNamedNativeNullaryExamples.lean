import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartINativeRawTerms

/-! # A fixed nullary native quantity is named without an authored chart -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NamedNativeNullaryExamples

open SHIGURE MvPolynomial WrittenDiagram VertexSignatures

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
  kind _ := true
  inputAt _ _ _ i := i.elim0
  outputAt _ _ _ := Subsingleton.elim _ _
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 0
  source := Fin.elim0
  target := Fin.elim0
  onSort g := g.elim0
  onShared g := g.elim0
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource g := g.elim0
  fixedTarget g := g.elim0
  parameterCount := 0
  coordinateFixed _ := True

private abbrev charts : V.ChartDeclarations := fun _ _ => False

private abbrev profile : NativeTyping.Profile V.signature V.kind :=
  fun p => .native (fun _ => V.coordinate_is_fixed (V.output p) trivial)

private def name : Fin profile.signature.primitiveCount :=
  Finite.equivFin profile.Named ⟨(0 : Fin 1), rfl⟩

private def component : DeclaredQuantity.Component profile.signature profile.quantityKind :=
  ⟨⟨name, (0 : Fin 1)⟩, rfl, profile.quantity_fixed name rfl⟩

private abbrev raw : DeclaredQuantity.NativeLaw profile.signature ℤ profile.quantityKind :=
  ⟨0, Fin.elim0, .quantity ⟨component⟩ (.scalar 1), .scalar 1⟩

private abbrev N : V.NativeSource ℤ :=
  ⟨profile, 1, fun _ => 0, fun _ => raw⟩

private theorem support : ScalarLawCompiler.NativeOccursAt (V := V) profile.original 0 raw :=
  ⟨fun j => j.elim0, ⟨rfl, trivial⟩, trivial⟩

private def noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

private def datum (a : ℤ) : SyntaxData V.signature ℤ where
  primitive _ _ := MvPolynomial.C a
  edge _ := 0
  frame i := (noFrame i).elim
  frameInverse i := (noFrame i).elim
  parameter := Fin.elim0

private abbrev c := RingHom.id ℤ

private theorem value {T : Type} [CommRing T] [Algebra ℤ T]
    (a : ℤ) (q : Fin profile.signature.primitiveCount)
    (j : Fin (profile.signature.rank (profile.signature.output q)))
    (x : profile.signature.InputCoordinate q → T) :
    ((profile.restrict (datum a).evaluate).primitive q j).run x = algebraMap ℤ T a :=
  MvPolynomial.aeval_C x a

private theorem typed (a : ℤ) (q : Fin profile.signature.primitiveCount) :
    NativeTyping.Multilinear (profile.restrict (datum a).evaluate) q := by
  intro T _ _
  refine ⟨{
    toFun := fun _ _ => algebraMap ℤ T a
    map_update_add' := by intro _ _ i; exact i.elim0
    map_update_smul' := by intro _ _ i; exact i.elim0
  }, ?_⟩
  intro x
  funext j
  exact (value a q j (fun i => x i.1 i.2)).symm

private theorem holds_at_one : N.Holds c (datum 1).evaluate := by
  letI := c.toAlgebra
  refine ⟨typed 1, fun i => ?_⟩
  apply (NativeTyping.raw_iff (profile.restrict (datum 1).evaluate) profile.quantity_fixed (typed 1) raw).mp
  intro T _ _ x
  change algebraMap ℤ T 1 *
      (((profile.restrict (datum 1).evaluate).primitive name (0 : Fin 1)).run
        (_ : profile.signature.InputCoordinate name → T)) +
      algebraMap ℤ T 0 = algebraMap ℤ T 1
  simp only [value, map_one, map_zero, one_mul, add_zero]

/-- A private fixed quantity component satisfies its original Law at value
one even though no coordinate readout is authored at its vertex. -/
theorem nullary_native_law_without_authored_readouts :
    (nativeWrittenPartILaw charts N 0 raw support).Holds
      (namedStructure (v := (0 : Fin V.vertexCount)) (T := ℤ) charts N c (datum 1).evaluate) :=
  nativeWrittenPartILaw_holds charts N 0 c _ raw support holds_at_one 0 rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidates.NamedNativeNullaryExamples
