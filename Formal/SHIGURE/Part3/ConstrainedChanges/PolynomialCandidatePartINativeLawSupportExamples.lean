import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartILaws

/-! # Original scalar and native Laws retain their declaring vertex

Both vertices contain the same shared carrier and native nullary quantity.
The native raw equality and the ordinary scalar equality are declared only at
vertex one. The same assembly candidate produces an actual model at that vertex,
where both original Laws have names.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PartINativeLawSupportExamples

open MvPolynomial WrittenDiagram VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 2
  carrierCount := 2
  sortOwner _ := .shared (fun _ => True) ⟨0, trivial⟩
  rank _ := 1
  primitiveCount := 2
  primitiveOwner _ := .shared (fun _ => True) ⟨0, trivial⟩
  arity _ := 0
  input _ := Fin.elim0
  output p := p
  degree _ := 0
  kind _ := true
  inputAt _ _ _ i := i.elim0
  outputAt _ _ _ := trivial
  sharedInput _ _ i := i.elim0
  sharedOutput _ _ := trivial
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

private def profile : NativeTyping.Profile V.signature V.kind :=
  fun p => if p = (1 : Fin 2) then
    .native (fun _ => V.coordinate_is_fixed (V.output p) trivial)
  else .polynomial

private theorem profile_marked : (profile (1 : Fin 2)).nativeFlag = true := rfl

private def nativeName : Fin profile.signature.primitiveCount :=
  Finite.equivFin profile.Named ⟨(1 : Fin 2), profile_marked⟩

private def component : DeclaredQuantity.Component profile.signature profile.quantityKind :=
  ⟨⟨nativeName, (0 : Fin 1)⟩, rfl, profile.quantity_fixed nativeName rfl⟩

private abbrev raw : DeclaredQuantity.NativeLaw profile.signature ℤ profile.quantityKind where
  count := 0
  ctx := Fin.elim0
  lhs := .quantity ⟨component⟩ (.scalar 1)
  rhs := .scalar 1

private def ordinary : ScalarLaw V.signature ℤ where
  variableCount := 0
  lawContext := Fin.elim0
  left := .variable (ScalarProbe.primitive (1 : Fin 2)
    (V.shared_is_fixed (V.output 1) trivial) (fun i => i.elim0) (0 : Fin 1))
  right := .scalar 1

private theorem ordinarySupported (v : Fin V.vertexCount) :
    ScalarLawCompiler.OccursAt (V := V) (fun f : Fin V.primitiveCount => f) v ordinary :=
  ⟨fun i => i.elim0, ⟨⟨⟨⟨1, trivial⟩, rfl⟩⟩, trivial, fun i => i.elim0⟩, trivial⟩

private theorem rawSupported (v : Fin V.vertexCount) :
    ScalarLawCompiler.NativeOccursAt (V := V) profile.original v raw :=
  ⟨fun i => i.elim0, ⟨trivial, trivial⟩, trivial⟩

private abbrev native : NativeTyping.Source V.signature ℤ V.kind V.vertexCount where
  profile := profile
  lawCount := 1
  lawVertex _ := owner
  law _ := raw

private abbrev L : Declarations V ℤ where
  translation i := i.1.elim0
  strict _ _ := C 1
  referenceValue a := a.1.property.elim
  referenceArrow a := a.1.property.elim
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 1
  scalarLawVertex _ := owner
  scalarLaw _ := ordinary
  scalarLawSupported _ := ordinarySupported owner
  native := native
  nativeLawSupported _ := rawSupported owner
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private def nativeNameAtOwner : (L.partILocalTheory owner).LawName :=
  L.nativePartILawName owner ⟨0, rfl⟩

private def ordinaryNameAtOwner : (L.partILocalTheory owner).LawName :=
  L.scalarPartILawName owner ⟨0, rfl⟩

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

private theorem ordinary_holds : ordinary.Holds c datum.evaluate := by
  intro T _ _ x
  change MvPolynomial.aeval
    (_ : V.signature.InputCoordinate (1 : Fin 2) → T) (C (1 : ℤ)) = algebraMap ℤ T 1
  exact MvPolynomial.aeval_C _ _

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
    strict := by
      rw [coefficients_evaluate]
      intro i j
      change C (1 : ℤ) = MvPolynomial.map c (C (1 : ℤ))
      simp only [map_one]
    frames := fun _ _ _ a => (noFrame a).elim
    fixedArrows := fun i => i.1.property.elim
    referenceAndShared :=
      ⟨fun i => i.1.property.elim, fun i => i.val.1.elim0, fun i => (noFrame i.val).elim⟩
    scalar := fun _ => ordinary_holds
    native := native_holds
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }

private def candidate : SemanticObject L.presentation c := ⟨datum.evaluate, admissible⟩

/-- The native assembly row yields the corresponding required Part I Law at
the original declaring vertex. -/
theorem original_native_law_holds :
    ((L.partILocalTheory owner).law nativeNameAtOwner).Holds (L.partILocalModel c candidate owner ℤ).obj :=
  (L.partILocalModel c candidate owner ℤ).property nativeNameAtOwner

/-- The ordinary scalar assembly row also yields its original required Part I Law. -/
theorem original_ordinary_scalar_law_holds :
    ((L.partILocalTheory owner).law ordinaryNameAtOwner).Holds (L.partILocalModel c candidate owner ℤ).obj :=
  (L.partILocalModel c candidate owner ℤ).property ordinaryNameAtOwner

/-- Both declaration trees can be retyped at the other vertex. -/
theorem original_laws_supported_at_other_vertex :
    ScalarLawCompiler.OccursAt (V := V) profile.original (0 : Fin 2) raw.declared.compile ∧
      ScalarLawCompiler.OccursAt (V := V) (fun f : Fin V.primitiveCount => f) (0 : Fin 2) ordinary :=
  ⟨ScalarLawCompiler.NativeOccursAt.compile (V := V) (kind := profile.quantityKind)
      profile.original 0 (l := raw) (rawSupported 0), ordinarySupported 0⟩

/-- The shared quantity does not create a second declaration of the raw native Law. -/
theorem original_native_law_has_no_other_occurrence : IsEmpty (L.NativeLawAt (0 : Fin 2)) :=
  ⟨fun i => (by decide : (1 : Fin 2) ≠ 0) i.property⟩

/-- The other vertex has no required Law names, though both declaration trees
can be retyped there. -/
theorem no_original_law_names_at_other_vertex : IsEmpty (L.partILocalTheory (0 : Fin 2)).LawName := by
  refine ⟨?_⟩
  rintro ⟨n⟩
  rcases n with ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | i | i
  · exact i.elim0
  · exact i.elim0
  · exact i.elim0
  · exact (by decide : (1 : Fin 2) ≠ 0) i.property
  · exact original_native_law_has_no_other_occurrence.false i

private abbrev privateQuantitySignature : VertexSignatures :=
  { V with
    primitiveOwner := fun _ => .privateAt owner
    inputAt := fun _ _ _ i => i.elim0
    outputAt := fun _ _ _ => trivial
    sharedInput := fun _ h => h.elim
    sharedOutput := fun _ h => h.elim
    fixedPrimitives := ⟨fun _ => False, fun _ h => h.elim⟩ }

private abbrev privateProfile : NativeTyping.Profile privateQuantitySignature.signature privateQuantitySignature.kind :=
  fun p => .native (fun _ => privateQuantitySignature.coordinate_is_fixed (privateQuantitySignature.output p) trivial)

private def privateNativeName : Fin privateProfile.signature.primitiveCount :=
  Finite.equivFin privateProfile.Named ⟨(1 : Fin 2), rfl⟩

private def privateComponent : DeclaredQuantity.Component privateProfile.signature privateProfile.quantityKind :=
  ⟨⟨privateNativeName, (0 : Fin 1)⟩, rfl, privateProfile.quantity_fixed privateNativeName rfl⟩

private abbrev zeroApplication : DeclaredQuantity.NativeLaw privateProfile.signature ℤ privateProfile.quantityKind where
  count := 0
  ctx := Fin.elim0
  lhs := .quantity ⟨privateComponent⟩ (.linear (.zero .scalar _) (.scalar 1))
  rhs := .scalar 0

/-- The written Law `q(0) = 0` is supported at the quantity's declaring vertex. -/
theorem native_zero_application_supported_at_owner :
    ScalarLawCompiler.NativeOccursAt (V := privateQuantitySignature) privateProfile.original owner zeroApplication :=
  ⟨fun i => i.elim0, ⟨rfl, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩

/-- Another vertex supports the normalized equality `0 = 0` but cannot
declare the written Law `q(0) = 0`. -/
theorem native_zero_application_rejected_without_quantity :
    ScalarLawCompiler.OccursAt (V := privateQuantitySignature) privateProfile.original (0 : Fin 2)
        zeroApplication.declared.compile ∧
      ¬ ScalarLawCompiler.NativeOccursAt (V := privateQuantitySignature) privateProfile.original (0 : Fin 2)
        zeroApplication := by
  refine ⟨⟨fun i => i.elim0, trivial, trivial⟩, ?_⟩
  intro h
  exact (by decide : (0 : Fin 2) ≠ owner) h.2.1.1

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PartINativeLawSupportExamples
