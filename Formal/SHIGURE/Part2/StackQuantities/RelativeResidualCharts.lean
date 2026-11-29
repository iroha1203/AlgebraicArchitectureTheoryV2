import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualDescent
import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraSheaf
import Formal.SHIGURE.Part2.Schemes.AffineAlgebraIdeals

/-! # Original residual ideal modules on affine atlas pieces

Implementation notes: the written all-coefficient ideal is transported to
the symmetric algebra of the actual quantity-module sections. Its associated
module and inclusion then use the actual affine algebra presentation of the
symmetric-algebra sheaf. These are local modules on atlas pieces. A general
test must pull back these original modules and descend them; recomputing the
image ideal on that test does not define its residual source.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct

universe u

section AbstractMono

variable {C D : Type*} [Category C] [Category D]

/-- A monic comparison of a pulled-back original inclusion remains mono
after changing the ambient coordinates by actual isomorphisms. -/
private theorem mapped_inclusion_mono (F : C ⥤ D) {I A B : C} {W Z : D}
    (v : I ⟶ A) (e : A ≅ B) (κ : F.obj A ≅ W) (c : F.obj B ≅ Z)
    (mono : Mono (F.map v ≫ κ.hom)) : Mono (F.map (v ≫ e.hom) ≫ c.hom) := by
  letI := mono
  letI : Mono (F.map v) := mono_of_mono (F.map v) κ.hom
  rw [F.map_comp]
  infer_instance

end AbstractMono

/-- A quasi-coherent module's original principal-open restriction is its
scalar-extension map. This comparison supplies primitive module carriers
on the actual affine atlas opens. -/
def principalRestrictionEquiv {X : Scheme.{u}} (M : X.Modules)
    (qc : IsQuasiCoherentModule M) (U : X.affineOpens) (r : Γ(X, U.1)) :
    letI : Algebra Γ(X, U.1) Γ(X, X.basicOpen r) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    (Γ(X, X.basicOpen r) ⊗[Γ(X, U.1)] M.val.obj (op U.1)) ≃ₗ[Γ(X, X.basicOpen r)]
      M.val.obj (op (X.basicOpen r)) := by
  let V := X.basicOpen r
  let ρ := (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
  letI : Algebra Γ(X, U.1) Γ(X, V) := ρ.toAlgebra
  letI : Module Γ(X, U.1) (M.val.obj (op V)) := Module.compHom _ ρ
  letI : IsScalarTower Γ(X, U.1) Γ(X, V) (M.val.obj (op V)) :=
    IsScalarTower.of_compHom Γ(X, U.1) Γ(X, V) _
  letI : IsLocalization.Away r Γ(X, V) := U.property.isLocalization_basicOpen r
  let g : M.val.obj (op U.1) →ₗ[Γ(X, U.1)] M.val.obj (op V) :=
    (M.val.map (homOfLE (X.basicOpen_le r)).op).hom
  letI : IsLocalizedModule (Submonoid.powers r) g :=
    affineSections_localize U.property M (qc U) r
  exact (IsLocalizedModule.isBaseChange (Submonoid.powers r) Γ(X, V) g).equiv

/-- A unit tensor maps to the actual sheaf restriction, rather than to
an independently chosen comparison of affine modules. -/
theorem principalRestrictionEquiv_unit {X : Scheme.{u}} (M : X.Modules)
    (qc : IsQuasiCoherentModule M) (U : X.affineOpens) (r : Γ(X, U.1))
    (x : M.val.obj (op U.1)) :
    letI : Algebra Γ(X, U.1) Γ(X, X.basicOpen r) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    principalRestrictionEquiv M qc U r (1 ⊗ₜ[Γ(X, U.1)] x) =
      (M.val.map (homOfLE (X.basicOpen_le r)).op) x := by
  let V := X.basicOpen r
  let ρ := (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
  letI : Algebra Γ(X, U.1) Γ(X, V) := ρ.toAlgebra
  letI : Module Γ(X, U.1) (M.val.obj (op V)) := Module.compHom _ ρ
  letI : IsScalarTower Γ(X, U.1) Γ(X, V) (M.val.obj (op V)) :=
    IsScalarTower.of_compHom Γ(X, U.1) Γ(X, V) _
  unfold principalRestrictionEquiv
  dsimp only
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B)
  (valid : P.Valid) (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- On a principal open of one fixed splitting chart, primitive module
carriers restrict by their actual scalar-extension maps and the original
set labels remain the same. -/
def principalCarrierIso (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (r : Γ(T.base, U.1)) :
    let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
    CarrierIso ((B.affineCarriers T c U).baseChange Γ(T.base, V.1))
      (B.affineCarriers T c V) := by
  let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
  exact {
    moduleIso := fun s => principalRestrictionEquiv ((B.moduleCarrier s).module T)
      ((valid.1.1 s).1 T) U r
    setIso := fun j => LinearEquiv.refl Γ(T.base, V.1) _ }

/-- The module component of the principal comparison is the original
restriction on unit tensors. -/
theorem principalCarrierIso_module_unit (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (r : Γ(T.base, U.1))
    (s : B.ModuleSort) (x : ((B.moduleCarrier s).module T).val.obj (op U.1)) :
    let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
    (principalCarrierIso P valid T c U r).moduleIso s (1 ⊗ₜ[Γ(T.base, U.1)] x) =
      (((B.moduleCarrier s).module T).val.map (homOfLE (T.base.basicOpen_le r)).op) x :=
  principalRestrictionEquiv_unit ((B.moduleCarrier s).module T) ((valid.1.1 s).1 T) U r x

/-- The unchanged label components preserve copying rows. This is only
the restriction within a fixed splitting, before comparing two splittings. -/
theorem principalCarrierIso_preservesCopying (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (r : Γ(T.base, U.1)) :
    let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
    (principalCarrierIso P valid T c U r).PreservesCopying := by
  classical
  let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
  change ∀ j (x : c.Label j), Copying.IsCopyRow (Finsupp.single x (1 : Γ(T.base, V.1)))
  intro j x
  exact Copying.isCopyRow_stateBasis (R := Γ(T.base, V.1)) x

/-- The actual symmetric algebra of the quantity module's affine sections.
This is the algebra occurring in the sheaf's canonical affine presentation. -/
abbrev AffineSymmetricAlgebra (T : CoGrothendieck F) (U : T.base.affineOpens) :=
  SymmetricAlgebra Γ(T.base, U.1)
    (((P.quantitySheaf valid atlas hA).module T).val.obj (op U.1))

/-- The written quantity coordinates are identified with the actual module
sections before taking any residual ideal or quotient. -/
def writtenCoordinateIso (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    SymmetricAlgebra Γ(T.base, U.1)
      (quantityModule (B.affineOperations valid.1 T c U) P.quantities) ≃ₐ[Γ(T.base, U.1)]
        AffineSymmetricAlgebra P valid atlas hA T U := by
  letI := B.affineAlgebra T U
  exact SHIGURE.symmetricMapEquiv (P.quantitySheafAffineEquiv valid atlas hA T c U)

/-- The actual quantity-module affine comparison supplies the generator
map of the coordinate algebra isomorphism. -/
theorem writtenCoordinateIso_ι (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    ∀ x : quantityModule (B.affineOperations valid.1 T c U) P.quantities,
      writtenCoordinateIso P valid atlas hA T c U (SymmetricAlgebra.ι Γ(T.base, U.1) _ x) =
        SymmetricAlgebra.ι Γ(T.base, U.1) _
          (P.quantitySheafAffineEquiv valid atlas hA T c U x) := by
  letI := B.affineAlgebra T U
  intro x
  exact SHIGURE.symmetricMapEquiv_ι (P.quantitySheafAffineEquiv valid atlas hA T c U) x

attribute [irreducible] writtenCoordinateIso

/-- The original all-monomial-coefficient ideal in actual affine quantity
coordinates. Canonical generators are used only to choose its presentation. -/
def atlasPieceIdeal (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    Ideal (AffineSymmetricAlgebra P valid atlas hA T U) := by
  letI := B.affineAlgebra T U
  let C := B.affineCarriers T c U
  let ops := B.affineOperations valid.1 T c U
  let setOps := B.affineSetOperations T c U
  let L := P.laws.instantiate C (P.allowedSets T c d U)
  exact (residualIdeal ops setOps P.quantities L
    (fun l => canonicalInputGenerators (C := C) (L.inputs l))).map
      (writtenCoordinateIso P valid atlas hA T c U).toRingHom

/-- Every spanning presentation gives the same actual atlas-piece ideal.
The independence theorem is applied to the original written Laws. -/
theorem atlasPieceIdeal_generators_independent
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    let C := B.affineCarriers T c U
    let ops := B.affineOperations valid.1 T c U
    let setOps := B.affineSetOperations T c U
    let L := P.laws.instantiate C (P.allowedSets T c d U)
    ∀ G : ∀ l, InputGenerators C (L.inputs l), (∀ l, (G l).Spans) →
      (residualIdeal ops setOps P.quantities L G).map
          (writtenCoordinateIso P valid atlas hA T c U).toRingHom =
        atlasPieceIdeal P valid atlas hA T c d U := by
  letI := B.affineAlgebra T U
  dsimp only
  intro G spans
  apply congrArg (Ideal.map (writtenCoordinateIso P valid atlas hA T c U).toRingHom)
  exact residualIdeal_generators_independent (B.affineOperations valid.1 T c U)
    (B.affineSetOperations T c U) P.quantities
    (P.laws.instantiate (B.affineCarriers T c U) (P.allowedSets T c d U))
    G (fun l => canonicalInputGenerators _) spans
    (fun l => canonicalInputGenerators_spans _)

attribute [irreducible] atlasPieceIdeal

/-- The actual affine algebra module is the pullback of the ambient
symmetric-algebra module, through its canonical algebra presentation. -/
def affineAmbientModuleIso (T : CoGrothendieck F) (U : T.base.affineOpens) :
    algebraUnderlyingModule (AffineAlgebraIdeals.algebraSheaf Γ(T.base, U.1)
      (AffineSymmetricAlgebra P valid atlas hA T U)) ≅
        (Scheme.Modules.pullback U.property.fromSpec).obj
          (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra
            ((P.quantitySheaf valid atlas hA).module T))) := by
  let E := (P.quantitySheaf valid atlas hA).module T
  let qc : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let C := SymmetricAlgebraSheaf.algebra E
  let e : (pullbackAlgebra U.property.fromSpec).obj C ≅
      AffineAlgebraIdeals.algebraSheaf Γ(T.base, U.1)
        (AffineSymmetricAlgebra P valid atlas hA T U) :=
    SymmetricAlgebraSheaf.affinePresentation E qc U
  exact (algebraUnderlyingFunctor (Spec Γ(T.base, U.1))).mapIso e.symm ≪≫
    (pullbackAlgebraUnderlyingModuleIso U.property.fromSpec C
      (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc)).symm

attribute [irreducible] affineAmbientModuleIso

/-- The original ideal module on this affine atlas piece. General tests
later pull back this whole module, rather than replacing it by an image. -/
def atlasPieceSource (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    (Spec Γ(T.base, U.1)).Modules :=
  AffineAlgebraIdeals.idealModule Γ(T.base, U.1)
    (AffineSymmetricAlgebra P valid atlas hA T U)
    (atlasPieceIdeal P valid atlas hA T c d U)

/-- Atlas residual sources are actual quasi-coherent modules, without
finite generation of the quantity types, relations or Law family. -/
theorem atlasPieceSource_quasiCoherent (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (U : T.base.affineOpens) :
    IsQuasiCoherentModule (atlasPieceSource P valid atlas hA T c d U) :=
  AffineAlgebraIdeals.idealModule_quasiCoherent _ _ _

/-- The original atlas ideal includes in the actual ambient symmetric
algebra module through its constructed affine presentation. -/
def atlasPieceInclusion (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    atlasPieceSource P valid atlas hA T c d U ⟶
      (Scheme.Modules.pullback U.property.fromSpec).obj
        (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra
          ((P.quantitySheaf valid atlas hA).module T))) :=
  AffineAlgebraIdeals.idealInclusion Γ(T.base, U.1)
      (AffineSymmetricAlgebra P valid atlas hA T U)
      (atlasPieceIdeal P valid atlas hA T c d U) ≫
    (affineAmbientModuleIso P valid atlas hA T U).hom

/-- Before arbitrary pullback the actual atlas ideal inclusion is mono.
Monicity after a general test is treated separately from this construction. -/
instance atlasPieceInclusion_mono (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    Mono (atlasPieceInclusion P valid atlas hA T c d U) := by
  change Mono (AffineAlgebraIdeals.idealInclusion Γ(T.base, U.1)
      (AffineSymmetricAlgebra P valid atlas hA T U)
      (atlasPieceIdeal P valid atlas hA T c d U) ≫
    (affineAmbientModuleIso P valid atlas hA T U).hom)
  infer_instance

/-- An arbitrary affine coefficient change retains the tensor of the
original atlas ideal as source, including when its image is zero. -/
def atlasPieceSourcePullbackIso (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (S : CommRingCat.{u}) [Algebra Γ(T.base, U.1) S] :
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(T.base, U.1) S)))).obj
        (atlasPieceSource P valid atlas hA T c d U) ≅
      tilde (ModuleCat.of S
        (S ⊗[(Γ(T.base, U.1) : CommRingCat.{u})] atlasPieceIdeal P valid atlas hA T c d U)) :=
  AffineAlgebraIdeals.idealPullbackIso Γ(T.base, U.1)
    (AffineSymmetricAlgebra P valid atlas hA T U) S
    (atlasPieceIdeal P valid atlas hA T c d U)

/-- The actual pullback of the original inclusion lands in the pullback of
the same ambient symmetric algebra, with the composed scheme map retained. -/
def atlasPiecePullbackInclusion (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (S : CommRingCat.{u}) [Algebra Γ(T.base, U.1) S] :
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(T.base, U.1) S)))).obj
        (atlasPieceSource P valid atlas hA T c d U) ⟶
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(T.base, U.1) S)) ≫ U.property.fromSpec)).obj
          (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra
            ((P.quantitySheaf valid atlas hA).module T))) :=
  (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(T.base, U.1) S)))).map
        (atlasPieceInclusion P valid atlas hA T c d U) ≫
    (Scheme.Modules.pullbackComp
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(T.base, U.1) S))) U.property.fromSpec).hom.app _

/-- Flatness of the coefficient map preserves the actual atlas inclusion.
The source pullback is constructed for every coefficient map above. -/
instance atlasPiecePullbackInclusion_mono (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (U : T.base.affineOpens) (S : CommRingCat.{u})
    [Algebra Γ(T.base, U.1) S] [Module.Flat Γ(T.base, U.1) S] :
    Mono (atlasPiecePullbackInclusion P valid atlas hA T c d U S) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(T.base, U.1) S))
  let A := AffineSymmetricAlgebra P valid atlas hA T U
  let I := atlasPieceIdeal P valid atlas hA T c d U
  let C := AffineAlgebraIdeals.algebraSheaf Γ(T.base, U.1) A
  let κ := pullbackAlgebraUnderlyingModuleIso f C
    (AffineAlgebraIdeals.algebraSheaf_quasiCoherent Γ(T.base, U.1) A)
  have mono : Mono ((Scheme.Modules.pullback f).map
      (AffineAlgebraIdeals.idealInclusion Γ(T.base, U.1) A I) ≫ κ.hom) :=
    inferInstanceAs (Mono (AffineAlgebraIdeals.idealPullbackInclusion Γ(T.base, U.1) A S I))
  exact mapped_inclusion_mono (Scheme.Modules.pullback f)
    (AffineAlgebraIdeals.idealInclusion Γ(T.base, U.1) A I)
    (affineAmbientModuleIso P valid atlas hA T U) κ
    ((Scheme.Modules.pullbackComp f U.property.fromSpec).app
      (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra
        ((P.quantitySheaf valid atlas hA).module T)))) mono

end SHIGURE.StackQuantities.ResidualCharts
