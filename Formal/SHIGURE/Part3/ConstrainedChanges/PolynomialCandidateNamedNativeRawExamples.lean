import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartINativeRawTerms

/-! # The literal native zero application has a nontrivial required Law

The ordinary named Part I structure interprets the scalar native quantity
as the constant one. It satisfies the normalized equation with that name,
but the actual Law from the raw syntax fails.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NamedNativeRawExamples

open SHIGURE MvPolynomial WrittenDiagram VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 1
  kind _ := true
  inputAt _ _ _ _ := Subsingleton.elim _ _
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

private abbrev raw : DeclaredQuantity.NativeLaw profile.signature ℤ profile.quantityKind where
  count := 0
  ctx := Fin.elim0
  lhs := .quantity ⟨component⟩ (.linear (.zero .scalar _) (.scalar 1))
  rhs := .scalar 0

private abbrev N : V.NativeSource ℤ where
  profile := profile
  lawCount := 1
  lawVertex := fun _ => 0
  law := fun _ => raw

private theorem support : ScalarLawCompiler.NativeOccursAt (V := V) profile.original 0 raw :=
  ⟨fun j => j.elim0, ⟨rfl, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩, trivial⟩

private abbrev sig := V.namedSignature charts N 0
private abbrev actualLaw : SHIGURE.Law sig := nativeWrittenPartILaw charts N 0 raw support

private def zeroTerm : SHIGURE.Term sig [] none :=
  SHIGURE.Term.app (sig := sig) (Γ := [])
    (Operation.total (Subtype.mk (Sum.inl (.scalarConstant 0)) trivial)) (fun j => nomatch j)

private abbrev normalizedOnly : SHIGURE.Theory where
  signature := sig
  LawName := PUnit
  law _ := SHIGURE.Law.equality zeroTerm zeroTerm

private def datum : SyntaxData V.signature ℤ where
  primitive _ _ := MvPolynomial.C 1
  edge _ := 0
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private def bad : SHIGURE.Structure sig where
  carrier := V.partICarrier 0 ℤ
  total f := (namedStructure (v := (0 : Fin V.vertexCount)) (T := ℤ)
    charts N (RingHom.id ℤ) datum.evaluate).total f
  quantity
    | .inl _, _ => fun _ => (1 : ℤ)
    | .inr _, _ => (1 : ℤ)
  relation p := p.elim
  partialDomain p := p.elim
  partialValue p := p.elim

private theorem bad_norm : normalizedOnly.Holds bad := by
  intro i
  exact (SHIGURE.Law.holds_equality_totalValue_iff zeroTerm zeroTerm bad).mpr fun _ => rfl

/-- In the full positive logic, the normalized-only Law does not imply the
actual required native Law. Its stated conclusion still applies `q` to zero. -/
theorem native_raw_zero_derivation_rejected :
    IsEmpty (SHIGURE.Derivation normalizedOnly actualLaw.input actualLaw.conclusion) := by
  refine ⟨fun d => ?_⟩
  have law : actualLaw.Holds bad := fun x hx => d.sound bad bad_norm x hx
  unfold actualLaw nativeWrittenPartILaw at law
  rw [SHIGURE.Law.holds_equality_totalValue_iff] at law
  have eq := law Assignment.empty
  change (1 : ℤ) = algebraMap ℤ ℤ ((RingHom.id ℤ) 0) at eq
  exact one_ne_zero (by simpa only [map_zero] using eq)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.NamedNativeRawExamples
