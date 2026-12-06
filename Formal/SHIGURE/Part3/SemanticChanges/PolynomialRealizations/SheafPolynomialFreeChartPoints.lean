import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeCharts

/-! # Typed points of actual framed polynomial inputs

The original carrier frames identify actual module-valued points with their
finite scalar coordinates. The whole typed assignment comparison retains
each original variable position and agrees with the actual finite input.

## Implementation notes

The established arbitrary-sheaf-map matrix theorem is specialized to a
coordinate projection. The original coproduct projection square transports
the section readout through actual frames before it is used on test points.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open scoped Matrix

/-- A native section-coordinate projection reads the same coordinate on every chart-algebra point. -/
private theorem affinePoint_coordinateProjection {X : Scheme.{u}} {E F : X.Modules}
    (H : E ⟶ F) (hE : IsQuasiCoherentModule E) (hF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Fintype ι] [Fintype κ]
    (bE : Module.Basis ι (X.presheaf.obj (op U.1)) (E.val.obj (op U.1)))
    (bF : Module.Basis κ (X.presheaf.obj (op U.1)) (F.val.obj (op U.1)))
    (index : κ → ι)
    (coordinates : ∀ y i, bF.equivFun (H.val.app (op U.1) y) i = bE.equivFun y (index i))
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op U.1)) S]
    (x : ModulePoint E (sheafAffineAlgebraTest U S)) (i : κ) :
    sheafAffineAlgebraPointEquiv F hF U bF S
        (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest U S)).map H) i =
      sheafAffineAlgebraPointEquiv E hE U bE S x (index i) := by
  classical
  letI : DecidableEq ι := Classical.decEq _
  letI : DecidableEq κ := Classical.decEq _
  have matrixEntry (k : κ) (j : ι) :
      LinearMap.toMatrix bE bF ((H.val.app (op U.1)).hom) k j =
        if j = index k then 1 else 0 := by
    rw [LinearMap.toMatrix_apply]
    change bF.equivFun (H.val.app (op U.1) (bE j)) k = _
    rw [coordinates, Module.Basis.equivFun_self]
  have h := congrFun (affinePolynomialModuleMap_point H hE hF U bE bF S x) i
  have matrixEq := funext (fun k => funext (fun j => matrixEntry k j))
  rw [matrixEq] at h
  apply h.trans
  simp [Matrix.mulVec, dotProduct]

variable {X : Scheme.{u}} [IsAffine X] {sig : Signature.{u}}
  (rank : sig.SortType → ℕ) (E : sig.SortType → X.Modules)
  (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)

omit [IsAffine X] in
/-- The actual framed carrier basis reads the inverse frame and original named coordinate. -/
theorem freeChartCarrierBasis_readout (s : sig.SortType) (x : (E s).val.obj (op ⊤))
    (j : ULift.{u} (Fin (rank s))) :
    (freeChartCarrierBasis rank E frame s).equivFun x j =
      freeModuleSheafSectionsEquiv X ⊤ (rank s) ((frame s).inv.val.app (op ⊤) x) j.down := by
  rw [freeChartCarrierBasis, Module.Basis.map_equivFun]
  change ((freePolynomialCarrierBasis X ⊤ (rank s)).reindex Equiv.ulift.symm).equivFun
    ((frame s).inv.val.app (op ⊤) x) j = _
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    ← Module.Basis.equivFun_apply, freePolynomialCarrierBasis_equivFun]
  rfl

omit [IsAffine X] in
/-- The actual framed input basis reads the inverse whole coproduct frame. -/
theorem freeChartInputBasis_readout (Γ : List sig.SortType)
    (x : (polynomialInputModule E Γ).val.obj (op ⊤)) (j : InputCoordinate rank Γ) :
    (freeChartInputBasis rank E frame Γ).equivFun x j =
      freePolynomialInputSectionsEquiv X ⊤ rank Γ
        ((freeChartInputFrame rank E frame Γ).inv.val.app (op ⊤) x) j := by
  rw [freeChartInputBasis, Module.Basis.map_equivFun]
  change (freePolynomialInputBasis X ⊤ rank Γ).equivFun
    ((freeChartInputFrame rank E frame Γ).inv.val.app (op ⊤) x) j = _
  rw [freePolynomialInputBasis_equivFun]

omit [IsAffine X] in
/-- Every framed section projection reads the same original typed scalar coordinate. -/
theorem freeChartInputBasis_projection (Γ : List sig.SortType)
    (x : (polynomialInputModule E Γ).val.obj (op ⊤))
    {s : sig.SortType} (v : Var Γ s) (j : ULift.{u} (Fin (rank s))) :
    (freeChartCarrierBasis rank E frame s).equivFun
        ((inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) ⟨s, v⟩).val.app (op ⊤) x) j =
      (freeChartInputBasis rank E frame Γ).equivFun x ⟨⟨s, v⟩, j.down⟩ := by
  have projection := inputCoproductProjection_map
    (fun p : (Σ s, Var Γ s) => (frame p.1).inv) ⟨s, v⟩
  change (freeChartInputFrame rank E frame Γ).inv ≫
      inputCoproductProjection
        (fun p : (Σ s, Var Γ s) => RealizationFamilies.Marked.freeModuleSheaf X (rank p.1)) ⟨s, v⟩ =
    inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) ⟨s, v⟩ ≫ (frame s).inv at projection
  have sectionValue := congrArg (fun h => h.val.app (op ⊤) x) projection
  rw [freeChartCarrierBasis_readout, freeChartInputBasis_readout,
    freePolynomialInputSectionsEquiv_apply]
  exact congrArg (fun y => freeModuleSheafSectionsEquiv X ⊤ (rank s) y j.down) sectionValue.symm

/-- The point coordinate of each original typed variable agrees with the coordinate of the true input point. -/
theorem freeChartInputPoint_readout (Γ : List sig.SortType)
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S]
    (x : ModulePoint (polynomialInputModule E Γ)
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S))
    {s : sig.SortType} (v : Var Γ s) (j : Fin (rank s)) :
    sheafAffineAlgebraPointEquiv (E s) (freeChartCarrier_rank rank E frame s).1.quasiCoherent
        ⟨⊤, isAffineOpen_top X⟩ (freeChartCarrierBasis rank E frame s) S
        ((polynomialInputPointEquiv E Γ (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S) x).get v) ⟨j⟩ =
      sheafAffineAlgebraPointEquiv (polynomialInputModule E Γ)
        (polynomialInputModule_finiteLocallyFree E Γ
          (fun s => (freeChartCarrier_rank rank E frame s).1)).quasiCoherent
        ⟨⊤, isAffineOpen_top X⟩ (freeChartInputBasis rank E frame Γ) S x ⟨⟨s, v⟩, j⟩ := by
  classical
  letI : Fintype (InputCoordinate rank Γ) := Fintype.ofFinite _
  rw [polynomialInputPointEquiv_apply]
  exact affinePoint_coordinateProjection
    (inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) ⟨s, v⟩)
    (polynomialInputModule_finiteLocallyFree E Γ
      (fun s => (freeChartCarrier_rank rank E frame s).1)).quasiCoherent
    (freeChartCarrier_rank rank E frame s).1.quasiCoherent
    ⟨⊤, isAffineOpen_top X⟩ (freeChartInputBasis rank E frame Γ)
    (freeChartCarrierBasis rank E frame s)
    (fun k => ⟨⟨s, v⟩, k.down⟩)
    (fun y k => freeChartInputBasis_projection rank E frame Γ y v k) S x ⟨j⟩

/-- Every actual carrier point has its original finite free scalar coordinates. -/
def freeChartCarrierPointEquiv (S : Type u) [CommRing S]
    [Algebra (X.presheaf.obj (op ⊤)) S] (s : sig.SortType) :
    ModulePoint (E s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S) ≃ (Fin (rank s) → S) where
  toFun x j := sheafAffineAlgebraPointEquiv (E s)
    (freeChartCarrier_rank rank E frame s).1.quasiCoherent
    ⟨⊤, isAffineOpen_top X⟩ (freeChartCarrierBasis rank E frame s) S x ⟨j⟩
  invFun x := (sheafAffineAlgebraPointEquiv (E s)
    (freeChartCarrier_rank rank E frame s).1.quasiCoherent
    ⟨⊤, isAffineOpen_top X⟩ (freeChartCarrierBasis rank E frame s) S).symm (fun j => x j.down)
  left_inv x := by
    apply (sheafAffineAlgebraPointEquiv (E s)
      (freeChartCarrier_rank rank E frame s).1.quasiCoherent
      ⟨⊤, isAffineOpen_top X⟩ (freeChartCarrierBasis rank E frame s) S).injective
    rw [Equiv.apply_symm_apply]
  right_inv x := by
    funext j
    exact congrFun (Equiv.apply_symm_apply (sheafAffineAlgebraPointEquiv (E s)
      (freeChartCarrier_rank rank E frame s).1.quasiCoherent
      ⟨⊤, isAffineOpen_top X⟩ (freeChartCarrierBasis rank E frame s) S) (fun k => x k.down)) ⟨j⟩

/-- The actual finite input and native typed assignments give the same whole scalar coordinate equivalence. -/
def freeChartAssignmentPointEquiv (Γ : List sig.SortType) (S : Type u) [CommRing S]
    [Algebra (X.presheaf.obj (op ⊤)) S] :
    Assignment (fun s => ModulePoint (E s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) Γ ≃
      (InputCoordinate rank Γ → S) :=
  (polynomialInputPointEquiv E Γ (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).symm.trans
    (sheafAffineAlgebraPointEquiv (polynomialInputModule E Γ)
      (polynomialInputModule_finiteLocallyFree E Γ
        (fun s => (freeChartCarrier_rank rank E frame s).1)).quasiCoherent
      ⟨⊤, isAffineOpen_top X⟩ (freeChartInputBasis rank E frame Γ) S)

/-- The whole assignment equivalence reads exactly the original typed carrier coordinates. -/
theorem freeChartAssignmentPointEquiv_apply (Γ : List sig.SortType) (S : Type u) [CommRing S]
    [Algebra (X.presheaf.obj (op ⊤)) S]
    (xs : Assignment (fun s => ModulePoint (E s)
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) Γ) :
    freeChartAssignmentPointEquiv rank E frame Γ S xs =
      assignmentCoordinatesEquiv rank S Γ (xs.map (fun s => freeChartCarrierPointEquiv rank E frame S s)) := by
  funext ⟨⟨s, v⟩, j⟩
  have h := freeChartInputPoint_readout rank E frame Γ S
    ((polynomialInputPointEquiv E Γ
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).symm xs) v j
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end SHIGURE.PolynomialRealizations
