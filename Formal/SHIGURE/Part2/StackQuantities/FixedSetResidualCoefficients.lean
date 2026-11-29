import Formal.SHIGURE.Part2.StackQuantities.FixedSetOriginalModels
import Formal.SHIGURE.Part2.StackQuantities.SymmetricLocalization
import Mathlib.Data.Finsupp.ToDFinsupp

/-! # Original fixed-set coordinates and residual coefficients

The free quantity coordinates retain their original quantity and domain
indices. The empty input tuple makes each formal residual constant in its
formal module variables, and the resulting ideal is the original Chapter 5
residual ideal after the actual coefficient map.

## Implementation notes

The ordinary coefficient algebra is kept arbitrary before the canonical
affine chart is substituted. Empty primitive module carriers are parameters,
so the canonical chart can be used without transporting dependent carrier
types. No finiteness or nontriviality assumption is imposed on the coefficient
ring, quantity domains, quantities, or Law inputs.
-/

noncomputable section
namespace SHIGURE.StackQuantities.FixedSetResidualCoefficients
open SHIGURE.Quantities AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
open scoped Classical TensorProduct
universe u

variable {k : Type u} [CommRing k] {sig : SHIGURE.Signature.{u}}
    {A : SHIGURE.Structure sig} (L : Presentation k A)
    {R : Type u} [CommRing R] [Algebra k R]
    (MC : PEmpty.{u+1} → ModuleCat.{u} R)

/-- Ordinary fixed-set carriers with the original domain names. The module
family is empty and can therefore be the actual affine chart's family. -/
def carriers : AffineCarriers R (fixedSetPrimitiveStructure L).ModuleSort
    (fixedSetPrimitiveStructure L).SetSort where
  moduleCarrier := MC
  setCarrier := L.Domain

/-- The empty primitive linear signature has its unique interpretation. -/
def operations : PrimitiveLinearInterpretation (carriers L MC)
    (fixedSetPrimitiveStructure L).linearSignature where
  map o := PEmpty.elim o

/-- Each original coordinate is named by its original nullary set operation. -/
def setOperations : PrimitiveSetInterpretation (carriers L MC)
    (fixedSetPrimitiveStructure L).setSignature where
  map o _ := o.2

/-- The original written Laws on the full, empty set-input tuple. -/
def laws : QuantityLawPresentation (carriers L MC) (fixedSetPrimitiveStructure L).setSignature
    (fixedSetQuantityProblem L).quantities :=
  (fixedSetQuantityProblem L).laws.instantiate (carriers L MC) (fun _ => Set.univ)

/-- The zero relation in an original fixed-set quantity leaves its original
free domain module unchanged, through the actual module quotient. -/
def quantityTypeEquiv (j : L.Quantity) :
    ((fixedSetQuantityProblem L).quantities.type j).module (carriers L MC) (operations L MC) ≃ₗ[R]
      (L.Domain j →₀ R) := by
  exact Submodule.quotEquivOfEqBot _ (by
    change LinearMap.range (0 : _ →ₗ[R] (L.Domain j →₀ R)) = ⊥
    exact LinearMap.range_zero)

/-- The actual quotient generator retains its original finitely supported
domain vector under the zero-relation comparison. -/
theorem quantityTypeEquiv_mkQ (j : L.Quantity) (v : L.Domain j →₀ R) :
    quantityTypeEquiv L MC j
      ((((fixedSetQuantityProblem L).quantities.type j).differential.eval (operations L MC)).range.mkQ v) = v := rfl

/-- The original small direct sum of quantity modules is the free module on
the original tagged coordinate names, without a finite indexing assumption. -/
def quantityModuleEquiv :
    quantityModule (operations L MC) (fixedSetQuantityProblem L).quantities ≃ₗ[R]
      (L.Coordinate →₀ R) :=
  (DFinsupp.mapRange.linearEquiv (quantityTypeEquiv L MC)).trans
    (sigmaFinsuppLequivDFinsupp R).symm

/-- The original quantity generator is the single coordinate with the same
quantity name and original domain element. -/
theorem quantityModuleEquiv_generator (j : L.Quantity) (x : L.Domain j) :
    quantityModuleEquiv L MC
      (quantityGenerator (operations L MC) (fixedSetQuantityProblem L).quantities j
        (Finsupp.single x 1)) = Finsupp.single ⟨j, x⟩ 1 := by
  apply (sigmaFinsuppLequivDFinsupp R).injective
  simp only [quantityModuleEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change DFinsupp.mapRange.linearEquiv (quantityTypeEquiv L MC)
      (DFinsupp.single j
        ((((fixedSetQuantityProblem L).quantities.type j).differential.eval (operations L MC)).range.mkQ
          (Finsupp.single x 1))) = _
  ext i y
  simp only [DFinsupp.mapRange.linearEquiv_apply, sigmaFinsuppLequivDFinsupp_apply]
  by_cases h : i = j
  · subst i
    simp
    exact congrArg (fun z : L.Domain j →₀ R => z y)
      (quantityTypeEquiv_mkQ L MC j (Finsupp.single x 1))
  · simp [Ne.symm h]

/-- The actual symmetric algebra of the original quantity module has the
original Chapter 5 polynomial coordinate names over any coefficient algebra. -/
def coordinateEquiv :
    SymmetricAlgebra R (quantityModule (operations L MC) (fixedSetQuantityProblem L).quantities) ≃ₐ[R]
      MvPolynomial L.Coordinate R :=
  (SHIGURE.symmetricMapEquiv (quantityModuleEquiv L MC)).trans
    (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne)

/-- The symmetric generator for each original named quantity argument is
precisely the polynomial variable bearing that same name. -/
theorem coordinateEquiv_generator (j : L.Quantity) (x : L.Domain j) :
    coordinateEquiv L MC
      (SymmetricAlgebra.ι R _
        (quantityGenerator (operations L MC) (fixedSetQuantityProblem L).quantities j
          (Finsupp.single x 1))) = MvPolynomial.X ⟨j, x⟩ := by
  change SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne
    (SHIGURE.symmetricMapEquiv (quantityModuleEquiv L MC) _) = _
  rw [SHIGURE.symmetricMapEquiv_ι, quantityModuleEquiv_generator]
  exact SymmetricAlgebra.equivMvPolynomial_ι_apply Finsupp.basisSingleOne (⟨j, x⟩ : L.Coordinate)

/-- The original fixed-set Law has its unique empty input over every
coefficient algebra; its quantity and Law indices remain unchanged. -/
def emptyInput (S : Type u) [CommRing S] [Algebra R S] (l : (laws L MC).Law) :
    ActualLawInput (carriers L MC) ((laws L MC).inputs l) S :=
  (fun i => Fin.elim0 i, fun i => Fin.elim0 i)

omit [Algebra k R] in
/-- Every actual input of an original fixed-set Law is the same empty tuple. -/
theorem input_unique (S : Type u) [CommRing S] [Algebra R S] (l : (laws L MC).Law)
    (v w : ActualLawInput (carriers L MC) ((laws L MC).inputs l) S) : v = w := by
  apply Prod.ext <;> funext i <;> exact Fin.elim0 i

/-- The original translated left-minus-right evaluated at the genuine
symmetric generators and the original empty input. -/
def constantResidual (l : (laws L MC).Law) :
    SymmetricAlgebra R (quantityModule (operations L MC) (fixedSetQuantityProblem L).quantities) :=
  ((laws L MC).left l).eval (operations L MC) (setOperations L MC)
      (fixedSetQuantityProblem L).quantities _ (SymmetricAlgebra.ι R _)
        (emptyInput L MC _ l) -
    ((laws L MC).right l).eval (operations L MC) (setOperations L MC)
      (fixedSetQuantityProblem L).quantities _ (SymmetricAlgebra.ι R _)
        (emptyInput L MC _ l)

/-- The formal residual for any original generating family and finite
support is constant in all formal module variables. Empty module inputs
remove those variables before any coefficient is extracted. -/
theorem formalResidual_eq_C
    (G : ∀ l, InputGenerators (carriers L MC) ((laws L MC).inputs l))
    (l : (laws L MC).Law) (γ : {γ // γ ∈ (laws L MC).allowedSets l})
    (F : FormalSupport (G l)) :
    formalResidual (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities
      (laws L MC) G l γ F = MvPolynomial.C (constantResidual L MC l) := by
  let B := SymmetricAlgebra R (quantityModule (operations L MC) (fixedSetQuantityProblem L).quantities)
  let P := MvPolynomial (FormalVariable (G l) F) B
  let c : B →ₐ[R] P := IsScalarTower.toAlgHom R B P
  change formalResidual (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities
    (laws L MC) G l γ F = c (constantResidual L MC l)
  unfold formalResidual constantResidual
  rw [map_sub,
    ScalarLawTerm.eval_map (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities c,
    ScalarLawTerm.eval_map (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities c]
  exact congrArg₂ (fun v w : ActualLawInput (carriers L MC) ((laws L MC).inputs l) P =>
    ((laws L MC).left l).eval (operations L MC) (setOperations L MC)
      (fixedSetQuantityProblem L).quantities P
      (c.toLinearMap.comp (SymmetricAlgebra.ι R _)) v -
    ((laws L MC).right l).eval (operations L MC) (setOperations L MC)
      (fixedSetQuantityProblem L).quantities P
      (c.toLinearMap.comp (SymmetricAlgebra.ι R _)) w)
    (input_unique L MC P l _ _) (input_unique L MC P l _ _)

/-- The original translated expression is evaluated on its original named
quantity generators over every coefficient algebra, before specialization. -/
theorem expressionTerm_eval (S : Type u) [CommRing S] [Algebra R S]
    [Algebra k S] [IsScalarTower k R S] (l : (laws L MC).Law)
    (t : Expression k L.Coordinate)
    (q : QuantityCandidate (operations L MC) (fixedSetQuantityProblem L).quantities S)
    (v : ActualLawInput (carriers L MC) ((laws L MC).inputs l) S) :
    (fixedSetExpressionTerm L l t).eval (operations L MC) (setOperations L MC)
        (fixedSetQuantityProblem L).quantities S q v =
      t.eval (fun x => q (quantityGenerator (operations L MC) (fixedSetQuantityProblem L).quantities
        x.1 (Finsupp.single x.2 1))) := by
  induction t with
  | scalar a => exact (IsScalarTower.algebraMap_apply k R S a).symm
  | quantity x =>
    change extendedQuantity (operations L MC) (fixedSetQuantityProblem L).quantities S q x.1
      (1 ⊗ₜ[R] Finsupp.single x.2 1) = _
    change (1 : S) * q (quantityGenerator (operations L MC) (fixedSetQuantityProblem L).quantities
      x.1 (Finsupp.single x.2 1)) = _
    exact one_mul _
  | add t t' ht ht' => exact congrArg₂ (· + ·) ht ht'
  | neg t ht => exact congrArg Neg.neg ht
  | mul t t' ht ht' => exact congrArg₂ (· * ·) ht ht'

/-- The ordinary polynomial coefficient map preserves the evaluation of the
original expression on its original coordinate variables. -/
private theorem expression_coefficients (t : Expression k L.Coordinate) :
    MvPolynomial.map (algebraMap k R)
        (t.eval (fun x => MvPolynomial.X x : L.Coordinate → MvPolynomial L.Coordinate k)) =
      t.eval (fun x => MvPolynomial.X x : L.Coordinate → MvPolynomial L.Coordinate R) := by
  induction t <;> simp [Expression.eval, MvPolynomial.algebraMap_apply, *]

/-- The constant symmetric residual is the original Chapter 5 residual under
the actual coordinate equivalence and the original coefficient map. -/
theorem coordinateEquiv_constantResidual (l : (laws L MC).Law) :
    coordinateEquiv L MC (constantResidual L MC l) =
      MvPolynomial.map (algebraMap k R) (L.residual l.1 l.2) := by
  let e := coordinateEquiv L MC
  change e.toAlgHom (constantResidual L MC l) = _
  unfold constantResidual
  rw [map_sub,
    ScalarLawTerm.eval_map (operations L MC) (setOperations L MC)
      (fixedSetQuantityProblem L).quantities e.toAlgHom,
    ScalarLawTerm.eval_map (operations L MC) (setOperations L MC)
      (fixedSetQuantityProblem L).quantities e.toAlgHom]
  change (fixedSetExpressionTerm L l (L.left l.1 l.2)).eval _ _ _ _ _ _ -
      (fixedSetExpressionTerm L l (L.right l.1 l.2)).eval _ _ _ _ _ _ = _
  rw [expressionTerm_eval, expressionTerm_eval]
  have generators : (fun x : L.Coordinate => e
      (SymmetricAlgebra.ι R _ (quantityGenerator (operations L MC)
        (fixedSetQuantityProblem L).quantities x.1 (Finsupp.single x.2 1)))) =
      (fun x : L.Coordinate => MvPolynomial.X (R := R) x) :=
    funext (fun x => coordinateEquiv_generator L MC x.1 x.2)
  change (L.left l.1 l.2).eval (fun x => e (SymmetricAlgebra.ι R _
      (quantityGenerator (operations L MC) (fixedSetQuantityProblem L).quantities x.1
        (Finsupp.single x.2 1)))) -
      (L.right l.1 l.2).eval (fun x => e (SymmetricAlgebra.ι R _
        (quantityGenerator (operations L MC) (fixedSetQuantityProblem L).quantities x.1
          (Finsupp.single x.2 1)))) = _
  rw [generators]
  change _ = MvPolynomial.map (algebraMap k R)
    ((L.left l.1 l.2).eval (fun x => MvPolynomial.X x) -
      (L.right l.1 l.2).eval (fun x => MvPolynomial.X x))
  rw [map_sub, expression_coefficients, expression_coefficients]

/-- Every extracted formal coefficient is the original constant residual or
zero, with no restriction on the selected generating family. -/
theorem formalResidual_coeff
    (G : ∀ l, InputGenerators (carriers L MC) ((laws L MC).inputs l))
    (l : (laws L MC).Law) (γ : {γ // γ ∈ (laws L MC).allowedSets l})
    (F : FormalSupport (G l)) (m : FormalVariable (G l) F →₀ ℕ) :
    MvPolynomial.coeff m
        (formalResidual (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities
          (laws L MC) G l γ F) = if 0 = m then constantResidual L MC l else 0 := by
  rw [formalResidual_eq_C, MvPolynomial.coeff_C]

/-- In the actual original polynomial coordinates, the entire formal
residual is the constant polynomial whose value is the original Chapter 5
left-minus-right residual after the coefficient map. -/
theorem formalResidual_coordinate
    (G : ∀ l, InputGenerators (carriers L MC) ((laws L MC).inputs l))
    (l : (laws L MC).Law) (γ : {γ // γ ∈ (laws L MC).allowedSets l})
    (F : FormalSupport (G l)) :
    MvPolynomial.map (coordinateEquiv L MC).toRingHom
        (formalResidual (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities
          (laws L MC) G l γ F) =
      MvPolynomial.C (MvPolynomial.map (algebraMap k R) (L.residual l.1 l.2)) := by
  rw [formalResidual_eq_C, MvPolynomial.map_C]
  exact congrArg MvPolynomial.C (coordinateEquiv_constantResidual L MC l)

/-- The all-monomial-coefficient ideal for the original empty-input Laws is
exactly generated by their original constant residuals. -/
theorem residualIdeal_eq_span
    (G : ∀ l, InputGenerators (carriers L MC) ((laws L MC).inputs l)) :
    residualIdeal (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities
        (laws L MC) G = Ideal.span (Set.range (constantResidual L MC)) := by
  unfold residualIdeal
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z ⟨l, γ, F, m, rfl⟩
    rw [formalResidual_coeff]
    split_ifs
    · exact Ideal.subset_span ⟨l, rfl⟩
    · exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro z ⟨l, rfl⟩
    apply Ideal.subset_span
    refine ⟨l, ⟨fun i => Fin.elim0 i, Set.mem_univ _⟩, (fun i => Fin.elim0 i), 0, ?_⟩
    rw [formalResidual_coeff]
    exact (if_pos rfl).symm

/-- The actual symmetric/free coordinate equivalence carries the full formal
coefficient ideal to the original Chapter 5 residual ideal after coefficient
extension. This retains every original Law name and its original input. -/
theorem residualIdeal_coordinate
    (G : ∀ l, InputGenerators (carriers L MC) ((laws L MC).inputs l)) :
    (residualIdeal (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities
      (laws L MC) G).map (coordinateEquiv L MC).toRingHom =
      L.residualIdeal.map (MvPolynomial.map (algebraMap k R)) := by
  rw [residualIdeal_eq_span, Ideal.map_span, SHIGURE.Quantities.Presentation.residualIdeal,
    Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext l
  exact coordinateEquiv_constantResidual L MC l

/-- A genuine isomorphism of the coefficient algebra returns the actual
quantity coordinates to the original Chapter 5 coefficient ring. -/
def coefficientCoordinateEquiv (e : R ≃ₐ[k] k) :
    let B := SymmetricAlgebra R (quantityModule (operations L MC) (fixedSetQuantityProblem L).quantities)
    letI : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    B ≃ₐ[k] MvPolynomial L.Coordinate k := by
  let B := SymmetricAlgebra R (quantityModule (operations L MC) (fixedSetQuantityProblem L).quantities)
  letI : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  letI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
  exact ((coordinateEquiv L MC).restrictScalars k).trans (MvPolynomial.mapAlgEquiv L.Coordinate e)

/-- Returning coefficients preserves every original named quantity generator. -/
theorem coefficientCoordinateEquiv_generator (e : R ≃ₐ[k] k) (j : L.Quantity) (x : L.Domain j) :
    coefficientCoordinateEquiv L MC e
      (SymmetricAlgebra.ι R _ (quantityGenerator (operations L MC)
        (fixedSetQuantityProblem L).quantities j (Finsupp.single x 1))) = MvPolynomial.X ⟨j, x⟩ := by
  change MvPolynomial.map e.toRingHom (coordinateEquiv L MC _) = _
  rw [coordinateEquiv_generator, MvPolynomial.map_X]

/-- Under an actual coefficient isomorphism, the complete formal coefficient
ideal becomes the original Chapter 5 residual ideal itself. -/
theorem coefficient_residualIdeal_coordinate (e : R ≃ₐ[k] k)
    (G : ∀ l, InputGenerators (carriers L MC) ((laws L MC).inputs l)) :
    let B := SymmetricAlgebra R (quantityModule (operations L MC) (fixedSetQuantityProblem L).quantities)
    letI : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    (residualIdeal (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities
      (laws L MC) G).map (coefficientCoordinateEquiv L MC e).toRingHom = L.residualIdeal := by
  let B := SymmetricAlgebra R (quantityModule (operations L MC) (fixedSetQuantityProblem L).quantities)
  letI : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  change (residualIdeal (operations L MC) (setOperations L MC) (fixedSetQuantityProblem L).quantities
    (laws L MC) G).map ((MvPolynomial.map e.toRingHom).comp (coordinateEquiv L MC).toRingHom) = _
  rw [← Ideal.map_map, residualIdeal_coordinate, Ideal.map_map]
  have scalar : e.toRingHom.comp (algebraMap k R) = RingHom.id k := by
    apply RingHom.ext
    intro a
    exact e.commutes a
  have composite : (MvPolynomial.map e.toRingHom).comp
      (MvPolynomial.map (algebraMap k R)) = RingHom.id (MvPolynomial L.Coordinate k) := by
    apply RingHom.ext
    intro p
    change MvPolynomial.map e.toRingHom (MvPolynomial.map (algebraMap k R) p) = p
    rw [MvPolynomial.map_map, scalar, MvPolynomial.map_id]
  rw [composite, Ideal.map_id]

section AffineCharts
open CategoryTheory.Pseudofunctor

variable (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (U : T.base.affineOpens)

/-- The canonical chart's actual symmetric quantity algebra has the original
polynomial coordinate names over its actual affine coefficient ring. -/
def affineCoordinateEquiv :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
    SymmetricAlgebra Γ(T.base, U.1)
        (quantityModule ((fixedSetPrimitiveStructure L).affineOperations
          (fixedSetQuantityProblem_valid L).1 T (fixedSetCanonicalChart L T) U)
          (fixedSetQuantityProblem L).quantities) ≃ₐ[Γ(T.base, U.1)]
      MvPolynomial L.Coordinate Γ(T.base, U.1) := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
  exact coordinateEquiv L
    ((fixedSetPrimitiveStructure L).affineCarriers T (fixedSetCanonicalChart L T) U).moduleCarrier

/-- The actual canonical affine chart preserves each original tagged quantity
generator under its symmetric/free polynomial coordinate equivalence. -/
theorem affineCoordinateEquiv_generator (j : L.Quantity) (x : L.Domain j) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
    affineCoordinateEquiv L T U (SymmetricAlgebra.ι Γ(T.base, U.1) _
      (quantityGenerator ((fixedSetPrimitiveStructure L).affineOperations
        (fixedSetQuantityProblem_valid L).1 T (fixedSetCanonicalChart L T) U)
        (fixedSetQuantityProblem L).quantities j (Finsupp.single x 1))) =
      MvPolynomial.X ⟨j, x⟩ := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
  exact coordinateEquiv_generator L
    ((fixedSetPrimitiveStructure L).affineCarriers T (fixedSetCanonicalChart L T) U).moduleCarrier j x

/-- On the canonical chart, the all-coefficient ideal of every original
empty-input Law is precisely the Chapter 5 ideal after the actual coefficient
map, for every original choice of formal input generators. -/
theorem affine_residualIdeal_coordinate :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
    let C := (fixedSetPrimitiveStructure L).affineCarriers T (fixedSetCanonicalChart L T) U
    let laws := (fixedSetQuantityProblem L).laws.instantiate C
      ((fixedSetQuantityProblem L).allowedSets T (fixedSetCanonicalChart L T)
        (fixedSetCommonLawChart L T (fixedSetCanonicalChart L T)) U)
    ∀ (G : ∀ l, InputGenerators C (laws.inputs l)),
      (residualIdeal ((fixedSetPrimitiveStructure L).affineOperations
        (fixedSetQuantityProblem_valid L).1 T (fixedSetCanonicalChart L T) U)
        ((fixedSetPrimitiveStructure L).affineSetOperations T (fixedSetCanonicalChart L T) U)
        (fixedSetQuantityProblem L).quantities laws G).map (affineCoordinateEquiv L T U).toRingHom =
      L.residualIdeal.map (MvPolynomial.map (algebraMap k Γ(T.base, U.1))) := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
  dsimp only
  let C := (fixedSetPrimitiveStructure L).affineCarriers T (fixedSetCanonicalChart L T) U
  intro G
  have linear : (fixedSetPrimitiveStructure L).affineOperations
      (fixedSetQuantityProblem_valid L).1 T (fixedSetCanonicalChart L T) U =
      operations L C.moduleCarrier := by
    unfold PrimitiveStructureOnStack.affineOperations operations
    congr 1
    funext o
    exact PEmpty.elim o
  rewrite [linear]
  exact residualIdeal_coordinate L C.moduleCarrier G

end AffineCharts

/-- The actual identity test of the represented coefficient spectrum. -/
def baseTest : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))) :=
  ⟨Spec (CommRingCat.of k), fixedSetBasePoint⟩

/-- The actual top affine open of the coefficient spectrum, including for
the zero coefficient ring. -/
def baseAffine : (Spec (CommRingCat.of k)).affineOpens := ⟨⊤, isAffineOpen_top _⟩

/-- The actual coefficient action on the top affine open is the canonical
inverse of the spectrum/global-sections comparison. -/
theorem base_algebraMap :
    letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
      (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
    algebraMap k Γ(Spec (CommRingCat.of k), ⊤) = (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := by
  change ((Spec (CommRingCat.of k)).presheaf.map
      (homOfLE (show (⊤ : (Spec (CommRingCat.of k)).Opens) ≤ ⊤ from le_top)).op).hom.comp
      ((Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k)))).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) = _
  have identity : (homOfLE (show (⊤ : (Spec (CommRingCat.of k)).Opens) ≤ ⊤ from le_top)).op =
      𝟙 (op (⊤ : (Spec (CommRingCat.of k)).Opens)) := Subsingleton.elim _ _
  rewrite [identity, CategoryTheory.Functor.map_id, Scheme.Hom.id_appTop]
  rfl

/-- The original top-affine coefficient action makes the actual ΓSpecIso a
k-algebra isomorphism, with no nontriviality hypothesis on k. -/
def baseCoefficientEquiv :
    letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
      (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
    Γ(Spec (CommRingCat.of k), ⊤) ≃ₐ[k] k := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  refine { (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv with commutes' := ?_ }
  intro a
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom (algebraMap k Γ(Spec (CommRingCat.of k), ⊤) a) = a
  rw [base_algebraMap]
  exact (Scheme.ΓSpecIso (CommRingCat.of k)).inv_hom_id_apply a

/-- The original canonical affine carriers at the actual coefficient test. -/
abbrev baseCarriers : AffineCarriers Γ(Spec (CommRingCat.of k), ⊤)
    (fixedSetPrimitiveStructure L).ModuleSort (fixedSetPrimitiveStructure L).SetSort :=
  (fixedSetPrimitiveStructure L).affineCarriers (baseTest (k := k))
    (fixedSetCanonicalChart L (baseTest (k := k))) (baseAffine (k := k))

/-- The original canonical affine primitive linear interpretation at the base. -/
abbrev baseOperations : PrimitiveLinearInterpretation (baseCarriers L)
    (fixedSetPrimitiveStructure L).linearSignature := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  exact (fixedSetPrimitiveStructure L).affineOperations (fixedSetQuantityProblem_valid L).1
    (baseTest (k := k)) (fixedSetCanonicalChart L (baseTest (k := k))) (baseAffine (k := k))

/-- The original named nullary set operations on the canonical base chart. -/
abbrev baseSetOperations : PrimitiveSetInterpretation (baseCarriers L)
    (fixedSetPrimitiveStructure L).setSignature :=
  (fixedSetPrimitiveStructure L).affineSetOperations (baseTest (k := k))
    (fixedSetCanonicalChart L (baseTest (k := k))) (baseAffine (k := k))

/-- The original written Laws with their actual full empty input subset. -/
abbrev baseLaws : QuantityLawPresentation (baseCarriers L) (fixedSetPrimitiveStructure L).setSignature
    (fixedSetQuantityProblem L).quantities :=
  (fixedSetQuantityProblem L).laws.instantiate (baseCarriers L) (fun _ => Set.univ)

/-- The actual original quantity module on the top affine coefficient chart. -/
abbrev baseQuantityModule : ModuleCat Γ(Spec (CommRingCat.of k), ⊤) := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  exact quantityModule (baseOperations L) (fixedSetQuantityProblem L).quantities

/-- The actual symmetric algebra before imposing the formal coefficient ideal. -/
abbrev baseQuantityAlgebra :=
  SymmetricAlgebra Γ(Spec (CommRingCat.of k), ⊤) (baseQuantityModule L)

/-- The original coefficient action on the actual symmetric quantity algebra.
It is an explicit output, so later consumers can choose this same action. -/
def baseQuantityAlgebraStructure : Algebra k (baseQuantityAlgebra L) := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  exact ((algebraMap Γ(Spec (CommRingCat.of k), ⊤) (baseQuantityAlgebra L)).comp
    (algebraMap k Γ(Spec (CommRingCat.of k), ⊤))).toAlgebra

/-- The original actual symmetric/free quantity coordinates identify with
the Chapter 5 coordinate algebra through the actual ΓSpec coefficient iso. -/
def baseCoordinateEquiv :
    letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
    baseQuantityAlgebra L ≃ₐ[k] L.CoordinateAlgebra := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
  exact coefficientCoordinateEquiv L (baseCarriers L).moduleCarrier (baseCoefficientEquiv L)

/-- The actual base-coordinate algebra iso preserves the original domain and
quantity tag on every symmetric generator. -/
theorem baseCoordinateEquiv_generator (j : L.Quantity) (x : L.Domain j) :
    letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
      (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
    baseCoordinateEquiv L (SymmetricAlgebra.ι Γ(Spec (CommRingCat.of k), ⊤) _
      (quantityGenerator (baseOperations L) (fixedSetQuantityProblem L).quantities j
        (Finsupp.single x 1))) = MvPolynomial.X ⟨j, x⟩ := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  exact coefficientCoordinateEquiv_generator L (baseCarriers L).moduleCarrier
    (baseCoefficientEquiv L) j x

/-- The actual canonical linear operations equal the unique empty-signature
interpretation; this normalizes the original formal residual construction. -/
private theorem baseOperations_eq : baseOperations L = operations L (baseCarriers L).moduleCarrier := by
  unfold baseOperations PrimitiveStructureOnStack.affineOperations operations
  congr 1
  funext o
  exact PEmpty.elim o

/-- The actual all-formal-coefficient ideal of the original fixed-set Laws
on the top affine chart, for the independently chosen input generators. -/
def baseResidualIdeal (G : ∀ l, InputGenerators (baseCarriers L) ((baseLaws L).inputs l)) :
    Ideal (baseQuantityAlgebra L) := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  exact residualIdeal (baseOperations L) (baseSetOperations L) (fixedSetQuantityProblem L).quantities
    (baseLaws L) G

/-- The base ideal is the original formal construction on the actual
canonical chart and its actual full empty-input Law chart. -/
theorem baseResidualIdeal_actual
    (G : ∀ l, InputGenerators (baseCarriers L) ((baseLaws L).inputs l)) :
    letI : Algebra k Γ((baseTest (k := k)).base, (baseAffine (k := k)).1) :=
      (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
    baseResidualIdeal L G =
      residualIdeal ((fixedSetPrimitiveStructure L).affineOperations (fixedSetQuantityProblem_valid L).1
        (baseTest (k := k)) (fixedSetCanonicalChart L (baseTest (k := k))) (baseAffine (k := k)))
        ((fixedSetPrimitiveStructure L).affineSetOperations (baseTest (k := k))
          (fixedSetCanonicalChart L (baseTest (k := k))) (baseAffine (k := k)))
        (fixedSetQuantityProblem L).quantities
        ((fixedSetQuantityProblem L).laws.instantiate (baseCarriers L)
          ((fixedSetQuantityProblem L).allowedSets (baseTest (k := k))
            (fixedSetCanonicalChart L (baseTest (k := k)))
            (fixedSetCommonLawChart L (baseTest (k := k))
              (fixedSetCanonicalChart L (baseTest (k := k)))) (baseAffine (k := k)))) G := rfl

/-- The original actual formal coefficient ideal becomes exactly the original
Chapter 5 residual ideal under the actual coordinate algebra isomorphism. -/
theorem base_residualIdeal_coordinate
    (G : ∀ l, InputGenerators (baseCarriers L) ((baseLaws L).inputs l)) :
    letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
    (baseResidualIdeal L G).map (baseCoordinateEquiv L).toRingHom = L.residualIdeal := by
  letI : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (fixedSetPrimitiveStructure L).affineAlgebra (baseTest (k := k)) (baseAffine (k := k))
  letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
  change (residualIdeal (baseOperations L) (baseSetOperations L) (fixedSetQuantityProblem L).quantities
    (baseLaws L) G).map (baseCoordinateEquiv L).toRingHom = _
  rewrite [baseOperations_eq]
  exact coefficient_residualIdeal_coordinate L (baseCarriers L).moduleCarrier (baseCoefficientEquiv L) G

/-- The actual formal coefficient quotient identifies with the original
Chapter 5 Law algebra, through the proved coordinate and ideal comparisons. -/
def baseResidualQuotientEquiv
    (G : ∀ l, InputGenerators (baseCarriers L) ((baseLaws L).inputs l)) :
    letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
    (baseQuantityAlgebra L ⧸ baseResidualIdeal L G) ≃ₐ[k] L.LawAlgebra := by
  letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
  exact Ideal.quotientEquivAlg _ _ (baseCoordinateEquiv L) (base_residualIdeal_coordinate L G).symm

/-- The quotient comparison sends the actual class of every symmetric
coordinate to the class of its actual Chapter 5 coordinate image. -/
theorem baseResidualQuotientEquiv_mk
    (G : ∀ l, InputGenerators (baseCarriers L) ((baseLaws L).inputs l)) (x : baseQuantityAlgebra L) :
    letI : Algebra k (baseQuantityAlgebra L) := baseQuantityAlgebraStructure L
    baseResidualQuotientEquiv L G (Ideal.Quotient.mkₐ k (baseResidualIdeal L G) x) =
      Ideal.Quotient.mkₐ k L.residualIdeal (baseCoordinateEquiv L x) := rfl


end SHIGURE.StackQuantities.FixedSetResidualCoefficients
