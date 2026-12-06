import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeInputs
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialStructures
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientNaturalEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedActualModels

/-! # Whole polynomial operations in actual free charts

Both semantic sides are independently defined. The existing whole sheaf
classification and free-chart classification are composed, and actual
free frames provide the input and output bases. No image model or chosen
coefficient certificate occurs in the semantic objects.

## Implementation notes

The carrier family is kept literal in both constructions. Consequently
the two primitive families are recovered by the established whole inverse,
even when a chosen frame identifies a separately presented module sheaf.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

variable {X : Scheme.{u}} [IsAffine X]

/-- Compose the two existing classifications on the top affine chart, retaining both independent targets. -/
def freeChartOperationEquiv (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι (X.presheaf.obj (op ⊤)) (E.val.obj (op ⊤)))
    (bF : Module.Basis κ (X.presheaf.obj (op ⊤)) (F.val.obj (op ⊤))) (d : ℕ) :
    {η : SheafNaturalMap E F // HasSheafDegreeLE E F d η} ≃
      BoundedPolynomialNaturalMap (X.presheaf.obj (op ⊤)) ι κ d :=
  (symmetricCoefficientSheafNaturalEquiv E F hE hF d).symm.trans
    (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF
      ⟨⊤, isAffineOpen_top X⟩ bE bF d)

/-- The composed whole equivalence reads the original operation on every algebra of the actual top section ring. -/
theorem freeChartOperationEquiv_app (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι (X.presheaf.obj (op ⊤)) (E.val.obj (op ⊤)))
    (bF : Module.Basis κ (X.presheaf.obj (op ⊤)) (F.val.obj (op ⊤))) (d : ℕ)
    (η : {η : SheafNaturalMap E F // HasSheafDegreeLE E F d η})
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S] (x : ι → S) :
    (freeChartOperationEquiv E F hE hF bE bF d η).val.app S x =
      sheafAffineCoordinateApp η.val hE.quasiCoherent hF.quasiCoherent
        ⟨⊤, isAffineOpen_top X⟩ bE bF S x := by
  let C := symmetricCoefficientSheaf E F d
  let c := (symmetricCoefficientSheafNaturalEquiv E F hE hF d).symm η
  have recovered : symmetricCoefficientSectionNaturalMap E F hE hF d c = η.val :=
    congrArg Subtype.val
      ((symmetricCoefficientSheafNaturalEquiv E F hE hF d).apply_symm_apply η)
  have topRestriction :
      C.val.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op c = c := by
    change C.presheaf.map _ c = c
    rw [show (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op =
      𝟙 (op (⊤ : X.Opens)) from Subsingleton.elim _ _, C.presheaf.map_id]
    rfl
  have h := symmetricCoefficientSectionApp_affine E F hE hF d c
    ⟨⊤, isAffineOpen_top X⟩ bE bF S x
  rw [topRestriction] at h
  change sheafAffineCoordinateApp
      (symmetricCoefficientSectionNaturalMap E F hE hF d c)
      hE.quasiCoherent hF.quasiCoherent ⟨⊤, isAffineOpen_top X⟩ bE bF S x = _ at h
  rw [recovered] at h
  exact h.symm

variable {sig : Signature.{u}} (rank : sig.SortType → ℕ)

/-- The numerical bounds are copied at their original total and quantity names. -/
def PrimitiveDegreeBounds.toSheaf (d : PrimitiveDegreeBounds sig) : SheafPolynomialDegreeBounds sig :=
  ⟨d.total, d.quantity⟩

omit [IsAffine X] in
/-- An actual free frame supplies the prescribed carrier rank. -/
theorem freeChartCarrier_rank (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) (s : sig.SortType) :
    IsFiniteLocallyFreeOfRank (E s) (rank s) :=
  (RealizationFamilies.Marked.freeModuleSheaf_finiteLocallyFreeOfRank X (rank s)).ofIso (frame s)

/-- The output basis retains the existing lifted output coordinates of the natural structure. -/
def freeChartCarrierBasis (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) (s : sig.SortType) :
    Module.Basis (ULift.{u} (Fin (rank s))) (X.presheaf.obj (op ⊤)) ((E s).val.obj (op ⊤)) :=
  ((freePolynomialCarrierBasis X ⊤ (rank s)).reindex Equiv.ulift.symm).map
    ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso (frame s)).toLinearEquiv

/-- The actual input frame retains every original typed position in the finite direct sum. -/
def freeChartInputFrame (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    (Γ : List sig.SortType) :
    polynomialInputModule (fun s => RealizationFamilies.Marked.freeModuleSheaf X (rank s)) Γ ≅
      polynomialInputModule E Γ :=
  Limits.Sigma.mapIso (fun p : (Σ s, Var Γ s) => frame p.1)

/-- The scalar basis of an actual framed input retains the complete original typed coordinate index. -/
def freeChartInputBasis (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    (Γ : List sig.SortType) :
    Module.Basis (InputCoordinate rank Γ) (X.presheaf.obj (op ⊤))
      ((polynomialInputModule E Γ).val.obj (op ⊤)) :=
  (freePolynomialInputBasis X ⊤ rank Γ).map
    ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso
      (freeChartInputFrame rank E frame Γ)).toLinearEquiv

/-- Actual free input and output frames instantiate the existing whole operation correspondence. -/
def freeChartPrimitiveEquiv (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    (Γ : List sig.SortType) (t : sig.SortType) (d : ℕ) :
    {η : SheafNaturalMap (polynomialInputModule E Γ) (E t) // HasSheafDegreeLE _ _ d η} ≃
      BoundedPolynomialNaturalMap (X.presheaf.obj (op ⊤))
        (InputCoordinate rank Γ) (ULift.{u} (Fin (rank t))) d :=
  freeChartOperationEquiv _ _
    (polynomialInputModule_finiteLocallyFree E Γ (fun s => (freeChartCarrier_rank rank E frame s).1))
    (freeChartCarrier_rank rank E frame t).1
    (freeChartInputBasis rank E frame Γ) (freeChartCarrierBasis rank E frame t) d

/-- Independent bounded algebraic primitives generate independent all-test operations on the given actual carriers. -/
def NaturalStructure.toSheafOnCarriers (A : NaturalStructure (X.presheaf.obj (op ⊤)) sig rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d)
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) :
    SheafPolynomialStructure X sig where
  carrier := E
  total f := ((freeChartPrimitiveEquiv rank E frame
    (sig.totalArity f).inputs (sig.totalArity f).output (d.total f)).symm
      ⟨A.total f, fun j => bounded.1 f j.down⟩).val
  quantity q := ((freeChartPrimitiveEquiv rank E frame
    (sig.quantityArity q).inputs (sig.quantityArity q).output (d.quantity q)).symm
      ⟨A.quantity q, fun j => bounded.2 q j.down⟩).val

/-- Every constructed all-test primitive has its original numerical degree bound. -/
theorem NaturalStructure.toSheafOnCarriers_bounded (A : NaturalStructure (X.presheaf.obj (op ⊤)) sig rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d)
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) :
    (NaturalStructure.toSheafOnCarriers rank A d bounded E frame).HasDegreeBounds d.toSheaf := by
  constructor
  · intro f
    exact ((freeChartPrimitiveEquiv rank E frame
      (sig.totalArity f).inputs (sig.totalArity f).output (d.total f)).symm
        ⟨A.total f, fun j => bounded.1 f j.down⟩).property
  · intro q
    exact ((freeChartPrimitiveEquiv rank E frame
      (sig.quantityArity q).inputs (sig.quantityArity q).output (d.quantity q)).symm
        ⟨A.quantity q, fun j => bounded.2 q j.down⟩).property

/-- Each independent all-test primitive reads as the original all-algebra natural map in its actual free frame. -/
def SheafPolynomialStructure.toChartNaturalStructure (A : SheafPolynomialStructure X sig)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.carrier s) :
    NaturalStructure (X.presheaf.obj (op ⊤)) sig rank where
  total f := (freeChartPrimitiveEquiv rank A.carrier frame
    (sig.totalArity f).inputs (sig.totalArity f).output (d.total f) ⟨A.total f, bounded.1 f⟩).val
  quantity q := (freeChartPrimitiveEquiv rank A.carrier frame
    (sig.quantityArity q).inputs (sig.quantityArity q).output (d.quantity q) ⟨A.quantity q, bounded.2 q⟩).val

/-- Actual frame extraction retains the original bound at every total and quantity coordinate. -/
theorem SheafPolynomialStructure.toChartNaturalStructure_bounded (A : SheafPolynomialStructure X sig)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.carrier s) :
    (SheafPolynomialStructure.toChartNaturalStructure rank A d bounded frame).HasDegreeBounds d := by
  constructor
  · intro f j
    exact (freeChartPrimitiveEquiv rank A.carrier frame
      (sig.totalArity f).inputs (sig.totalArity f).output (d.total f) ⟨A.total f, bounded.1 f⟩).property ⟨j⟩
  · intro q j
    exact (freeChartPrimitiveEquiv rank A.carrier frame
      (sig.quantityArity q).inputs (sig.quantityArity q).output (d.quantity q) ⟨A.quantity q, bounded.2 q⟩).property ⟨j⟩

/-- Re-extracting actual all-test operations retains both entire original algebraic primitive families. -/
theorem NaturalStructure.freeChart_roundtrip (A : NaturalStructure (X.presheaf.obj (op ⊤)) sig rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d)
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) :
    SheafPolynomialStructure.toChartNaturalStructure rank
      (NaturalStructure.toSheafOnCarriers rank A d bounded E frame) d
      (NaturalStructure.toSheafOnCarriers_bounded rank A d bounded E frame) frame = A := by
  apply NaturalStructure.ext
  · funext f
    change (freeChartPrimitiveEquiv rank E frame (sig.totalArity f).inputs
      (sig.totalArity f).output (d.total f)
        ((freeChartPrimitiveEquiv rank E frame (sig.totalArity f).inputs
          (sig.totalArity f).output (d.total f)).symm
            ⟨A.total f, fun j => bounded.1 f j.down⟩)).val = A.total f
    exact congrArg Subtype.val ((freeChartPrimitiveEquiv rank E frame (sig.totalArity f).inputs
      (sig.totalArity f).output (d.total f)).apply_symm_apply
        ⟨A.total f, fun j => bounded.1 f j.down⟩)
  · funext q
    change (freeChartPrimitiveEquiv rank E frame (sig.quantityArity q).inputs
      (sig.quantityArity q).output (d.quantity q)
        ((freeChartPrimitiveEquiv rank E frame (sig.quantityArity q).inputs
          (sig.quantityArity q).output (d.quantity q)).symm
            ⟨A.quantity q, fun j => bounded.2 q j.down⟩)).val = A.quantity q
    exact congrArg Subtype.val ((freeChartPrimitiveEquiv rank E frame (sig.quantityArity q).inputs
      (sig.quantityArity q).output (d.quantity q)).apply_symm_apply
        ⟨A.quantity q, fun j => bounded.2 q j.down⟩)

/-- Reconstructing actual framed primitives retains the whole original sheaf structure on every test. -/
theorem SheafPolynomialStructure.freeChart_roundtrip (A : SheafPolynomialStructure X sig)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.carrier s) :
    NaturalStructure.toSheafOnCarriers rank
      (SheafPolynomialStructure.toChartNaturalStructure rank A d bounded frame) d
      (SheafPolynomialStructure.toChartNaturalStructure_bounded rank A d bounded frame)
      A.carrier frame = A := by
  refine @SheafPolynomialStructure.ext X sig
    (NaturalStructure.toSheafOnCarriers rank
      (SheafPolynomialStructure.toChartNaturalStructure rank A d bounded frame) d
      (SheafPolynomialStructure.toChartNaturalStructure_bounded rank A d bounded frame)
      A.carrier frame) A rfl ?_ ?_
  · apply heq_of_eq
    funext f
    change ((freeChartPrimitiveEquiv rank A.carrier frame (sig.totalArity f).inputs
      (sig.totalArity f).output (d.total f)).symm
        (freeChartPrimitiveEquiv rank A.carrier frame (sig.totalArity f).inputs
          (sig.totalArity f).output (d.total f) ⟨A.total f, bounded.1 f⟩)).val = A.total f
    exact congrArg Subtype.val ((freeChartPrimitiveEquiv rank A.carrier frame
      (sig.totalArity f).inputs (sig.totalArity f).output (d.total f)).symm_apply_apply
        ⟨A.total f, bounded.1 f⟩)
  · apply heq_of_eq
    funext q
    change ((freeChartPrimitiveEquiv rank A.carrier frame (sig.quantityArity q).inputs
      (sig.quantityArity q).output (d.quantity q)).symm
        (freeChartPrimitiveEquiv rank A.carrier frame (sig.quantityArity q).inputs
          (sig.quantityArity q).output (d.quantity q) ⟨A.quantity q, bounded.2 q⟩)).val = A.quantity q
    exact congrArg Subtype.val ((freeChartPrimitiveEquiv rank A.carrier frame
      (sig.quantityArity q).inputs (sig.quantityArity q).output (d.quantity q)).symm_apply_apply
        ⟨A.quantity q, bounded.2 q⟩)

end SHIGURE.PolynomialRealizations
