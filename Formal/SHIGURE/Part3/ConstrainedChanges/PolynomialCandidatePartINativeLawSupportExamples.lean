import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartILaws

/-! # An original raw native quantity Law has exactly its original vertex support

There are two private rank-one carriers with chosen coordinates. Only
the nullary operation at vertex one belongs to the native profile.
The original unnormalized syntax applies that native quantity to the
scalar unit and requires its value to be one. The Law is evaluated by the
original assembly and contributes a genuine LawName at its owner vertex.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PartINativeLawSupportExamples

open MvPolynomial WrittenDiagram VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 2
  carrierCount := 2
  sortOwner s := .privateAt s
  rank _ := 1
  primitiveCount := 2
  primitiveOwner p := .privateAt p
  arity _ := 0
  input _ := Fin.elim0
  output p := p
  degree _ := 0
  kind _ := true
  inputAt _ _ _ i := i.elim0
  outputAt _ _ h := h
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 0
  source := Fin.elim0
  target := Fin.elim0
  onSort g := g.elim0
  onShared g := g.elim0
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0
  coordinateFixed _ := True

private abbrev c := RingHom.id ℤ
private abbrev owner : Fin V.vertexCount := 1
private abbrev ownerSort : V.SortAt owner := ⟨1, rfl⟩

private def profile : NativeTyping.Profile V.signature V.kind :=
  fun p => if p = (1 : Fin 2) then
    .native (fun _ => V.coordinate_is_fixed (V.output p) trivial)
  else .polynomial

private theorem profile_marked : (profile (1 : Fin 2)).nativeFlag = true := rfl

private def nativeName : Fin profile.signature.primitiveCount :=
  Finite.equivFin profile.Named ⟨(1 : Fin 2), profile_marked⟩

private theorem original_name : profile.original nativeName = (1 : Fin 2) :=
  congrArg Subtype.val ((Finite.equivFin profile.Named).symm_apply_apply
    ⟨(1 : Fin 2), profile_marked⟩)

private def component : DeclaredQuantity.Component profile.signature profile.quantityKind :=
  ⟨⟨nativeName, (0 : Fin 1)⟩, rfl, profile.quantity_fixed nativeName rfl⟩

private abbrev raw : DeclaredQuantity.NativeLaw profile.signature ℤ profile.quantityKind where
  count := 0
  ctx := Fin.elim0
  lhs := .quantity ⟨component⟩ (.scalar 1)
  rhs := .scalar 1

private abbrev native : NativeTyping.Source V.signature ℤ V.kind where
  profile := profile
  lawCount := 1
  law _ := raw

private abbrev L : Declarations V ℤ where
  translation i := i.1.elim0
  strict i := i.property.elim
  referenceValue a := a.1.property.elim
  referenceArrow a := a.1.property.elim
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 0
  scalarLaw := Fin.elim0
  native := native
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private def occurrence : L.NativeLawAt owner := by
  refine ⟨0, fun i => i.elim0, ⟨⟨trivial, ⟨⟨⟨ownerSort, ?_⟩⟩, ?_, fun i => i.elim0⟩⟩, trivial⟩, trivial⟩
  · change profile.signature.originalSort (1 : Fin 2) =
      profile.signature.originalSort (profile.original nativeName)
    rw [original_name]
  · change (1 : Fin 2) = profile.original nativeName
    exact original_name.symm

private def name : (L.partILocalTheory owner).LawName :=
  L.nativePartILawName owner occurrence

private def datum : SyntaxData V.signature ℤ where
  primitive _ _ := C 1
  edge _ := 0
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private def noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

private theorem value_one {T : Type} [CommRing T] [Algebra ℤ T]
    (q : Fin profile.signature.primitiveCount) (j : Fin (profile.signature.rank (profile.signature.output q)))
    (x : profile.signature.InputCoordinate q → T) :
    ((profile.restrict datum.evaluate).primitive q j).run x = algebraMap ℤ T 1 :=
  MvPolynomial.aeval_C x 1

private theorem typed (q : Fin profile.signature.primitiveCount) :
    NativeTyping.Multilinear (profile.restrict datum.evaluate) q := by
  intro T _ _
  refine ⟨{
    toFun := fun _ _ => algebraMap ℤ T 1
    map_update_add' := by intro _ _ i; exact i.elim0
    map_update_smul' := by intro _ _ i; exact i.elim0
  }, ?_⟩
  intro x
  funext j
  exact (value_one q j (fun a => x a.1 a.2)).symm

private theorem compiled : raw.declared.compile.Holds c (profile.restrict datum.evaluate) := by
  intro T _ _ x
  change algebraMap ℤ T 1 *
      (((profile.restrict datum.evaluate).primitive nativeName (0 : Fin 1)).run
        (_ : profile.signature.InputCoordinate nativeName → T)) +
    algebraMap ℤ T 0 = algebraMap ℤ T 1
  simp only [value_one, map_zero, map_one, one_mul, add_zero]

private theorem native_holds : L.native.Holds c datum.evaluate := by
  letI := c.toAlgebra
  refine ⟨typed, fun _ => ?_⟩
  exact (NativeTyping.raw_iff (profile.restrict datum.evaluate) profile.quantity_fixed typed raw).mp compiled

private theorem admissible : SemanticAdmissible L.presentation c datum.evaluate := by
  apply (L.semantic_iff c _).mpr
  refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
  exact {
    degree := by
      rw [coefficients_evaluate]
      intro p j ν hν
      letI : IsEmpty (V.signature.InputCoordinate p) := ⟨fun i => i.1.elim0⟩
      have zero : ν = 0 := Subsingleton.elim _ _
      simp [zero] at hν
    equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
    preservation := fun i => i.1.elim0
    strict := fun i => i.property.elim
    frames := fun _ _ _ a => (noFrame a).elim
    fixedArrows := fun i => i.1.property.elim
    referenceAndShared := ⟨fun i => i.1.property.elim, fun i => i.val.1.elim0, fun i => i.property.elim⟩
    scalar := fun i => i.elim0
    native := native_holds
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }

private def candidate : SemanticObject L.presentation c := ⟨datum.evaluate, admissible⟩

/-- The raw native Law contributes an actual required Part I Law at its owner,
and the independent model comes from the original admissible coefficient array. -/
theorem original_native_law_holds :
    ((L.partILocalTheory owner).law name).Holds (L.partILocalModel c candidate owner ℤ).obj :=
  (L.partILocalModel c candidate owner ℤ).property name

/-- The same original native Law has no occurrence in the vertex theory that
does not own the quantity. Its raw assembly equation is still present. -/
theorem original_native_law_has_no_other_occurrence : IsEmpty (L.NativeLawAt (0 : Fin 2)) := by
  refine ⟨fun i => ?_⟩
  have support := i.property.2.1.1.2.2.1
  change (0 : Fin 2) = profile.original nativeName at support
  rw [original_name] at support
  exact (by decide : (0 : Fin 2) ≠ 1) support

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PartINativeLawSupportExamples
