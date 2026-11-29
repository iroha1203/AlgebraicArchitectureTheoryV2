import Formal.SHIGURE.Part2.Schemes.QuasiCoherentSheafAlgebras
import Formal.SHIGURE.Part2.Schemes.ModuleTensor
import Formal.SHIGURE.Part2.Schemes.TensorPullback
import Formal.SHIGURE.Part2.Schemes.AlgebraModuleMaps
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # Algebra operations on actual module sheaves

Appendix B.5 descends multiplication and unit as module maps before
recovering the algebra sheaf. This file provides that recovery on actual
sections, and the operation maps of an algebra under the structure sheaf.

## Implementation notes

Multiplication is a map from the sheafified tensor product. Its associated
presheaf map supplies a bilinear product on every open. The ring laws are
stated separately from the operation data. Recovering the sheaf of rings
uses reflection of the sheaf condition by the forgetful functor to
abelian groups; the additive sheaf is the original module sheaf.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped TensorProduct

noncomputable section

universe u v

variable {X : Scheme.{u}}

/-- The structure morphism is the linear unit operation of the algebra
in Appendix B.5. Its source is the actual structure sheaf module. -/
def algebraUnitMap (C : Under X.sheaf) : unitModule X ⟶ algebraUnderlyingModule C where
  val :=
    { app := fun U => ModuleCat.ofHom (X := (unitModule X).val.obj U)
        (Y := (algebraUnderlyingModule C).val.obj U)
        { toFun := C.hom.val.app U
          map_add' := map_add _
          map_smul' := fun r s => by
            let r' : X.presheaf.obj U := r
            let s' : X.presheaf.obj U := s
            change C.hom.val.app U (r' * s') = C.hom.val.app U r' * C.hom.val.app U s'
            exact map_mul _ _ _ }
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        exact congrArg (fun f : X.presheaf.obj U ⟶ C.right.val.obj V => f r)
          (C.hom.val.naturality i) }

/-- Sectionwise ring multiplication induces a bilinear map from the tensor presheaf, compatible with
 restriction of sections. -/
private def algebraMulPresheafMap (C : Under X.sheaf) :
    tensorPresheaf (algebraUnderlyingModule C) (algebraUnderlyingModule C) ⟶
      (algebraUnderlyingModule C).val where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun (a b : (algebraUnderlyingModule C).val.obj U) =>
      (show C.right.val.obj U from a) * (show C.right.val.obj U from b))
    (by
      intro a b c
      let a' : C.right.val.obj U := a
      let b' : C.right.val.obj U := b
      let c' : C.right.val.obj U := c
      change (a' + b') * c' = a' * c' + b' * c'
      exact add_mul _ _ _)
    (by
      intro r a b
      let r' : X.presheaf.obj U := r
      let a' : C.right.val.obj U := a
      let b' : C.right.val.obj U := b
      let action : X.presheaf.obj U ⟶ C.right.val.obj U := C.hom.val.app U
      change (action r' * a') * b' = action r' * (a' * b')
      exact mul_assoc _ _ _)
    (by
      intro a b c
      let a' : C.right.val.obj U := a
      let b' : C.right.val.obj U := b
      let c' : C.right.val.obj U := c
      change a' * (b' + c') = a' * b' + a' * c'
      exact mul_add _ _ _)
    (by
      intro r a b
      let r' : X.presheaf.obj U := r
      let a' : C.right.val.obj U := a
      let b' : C.right.val.obj U := b
      let action : X.presheaf.obj U ⟶ C.right.val.obj U := C.hom.val.app U
      change a' * (action r' * b') = action r' * (a' * b')
      exact mul_left_comm _ _ _)
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    let a' : C.right.val.obj U := a
    let b' : C.right.val.obj U := b
    change C.right.val.map i a' * C.right.val.map i b' = C.right.val.map i (a' * b')
    exact (map_mul _ _ _).symm

/-- The multiplication of the actual algebra factors through the tensor
sheaf universal property. This is the binary operation descended in B.5. -/
def algebraMulMap (C : Under X.sheaf) :
    tensorModule (algebraUnderlyingModule C) (algebraUnderlyingModule C) ⟶
      algebraUnderlyingModule C :=
  (tensorModuleHomEquiv _ _ _).symm (algebraMulPresheafMap C)

/-- The tensor operation reads as the original ring multiplication on
every open; no identification of section tensors with sheaf tensors is needed. -/
theorem algebraMulMap_tmul (C : Under X.sheaf) (U : X.Opensᵒᵖ)
    (a b : C.right.val.obj U) :
    (tensorModuleHomEquiv _ _ _ (algebraMulMap C)).app U (a ⊗ₜ[X.presheaf.obj U] b) = a * b := by
  rw [algebraMulMap, Equiv.apply_symm_apply]
  rfl

/-- The two operations used to reconstruct the algebra in Appendix B.5.
Implementation notes: the carrier remains an actual module sheaf, with
unit and tensor multiplication as data and ring laws supplied separately. -/
structure ModuleAlgebraOperations (M : X.Modules) where
  /-- The linear structure map from the structure sheaf. -/
  unit : unitModule X ⟶ M
  /-- The bilinear multiplication on the actual tensor sheaf. -/
  mul : tensorModule M M ⟶ M

namespace ModuleAlgebraOperations

variable {M : X.Modules} (A : ModuleAlgebraOperations M)

/-- The designated unit on a given open, read from the linear unit map. -/
def one (U : X.Opensᵒᵖ) : M.val.obj U := A.unit.val.app U (1 : X.presheaf.obj U)

/-- The bilinear section product induced by the tensor sheaf map. -/
def product (U : X.Opensᵒᵖ) (a b : M.val.obj U) : M.val.obj U :=
  (tensorModuleHomEquiv M M M A.mul).app U (a ⊗ₜ[X.presheaf.obj U] b)

/-- Restriction of the designated section agrees with the unit on the
smaller open, by naturality of the unit operation. -/
theorem restrict_one {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    M.val.map i (A.one U) = A.one V := by
  rw [one, ← PresheafOfModules.naturality_apply]
  change A.unit.val.app V (X.presheaf.map i (1 : X.presheaf.obj U)) = _
  rw [map_one]
  rfl

/-- Restriction preserves the product, by naturality of the bilinear
presheaf map associated to the sheaf tensor operation. -/
theorem restrict_product {U V : X.Opensᵒᵖ} (i : U ⟶ V) (a b : M.val.obj U) :
    M.val.map i (A.product U a b) =
      A.product V (M.val.map i a) (M.val.map i b) := by
  exact (PresheafOfModules.naturality_apply
    (tensorModuleHomEquiv M M M A.mul) i (a ⊗ₜ[X.presheaf.obj U] b)).symm

/-- Bilinearity supplies left distributivity independently of the ring laws. -/
theorem product_add (U : X.Opensᵒᵖ) (a b c : M.val.obj U) :
    A.product U a (b + c) = A.product U a b + A.product U a c := by
  simp only [product, TensorProduct.tmul_add, map_add]

/-- Bilinearity supplies right distributivity independently of the ring laws. -/
theorem add_product (U : X.Opensᵒᵖ) (a b c : M.val.obj U) :
    A.product U (a + b) c = A.product U a c + A.product U b c := by
  simp only [product, TensorProduct.add_tmul, map_add]

/-- Multiplication is linear in the first argument over the section ring. -/
theorem smul_product (U : X.Opensᵒᵖ) (r : X.presheaf.obj U) (a b : M.val.obj U) :
    A.product U (r • a) b = r • A.product U a b := by
  unfold product
  rw [← TensorProduct.smul_tmul']
  exact (((tensorModuleHomEquiv M M M A.mul).app U).hom.map_smul r _)

/-- Multiplication is linear in the second argument over the section ring. -/
theorem product_smul (U : X.Opensᵒᵖ) (r : X.presheaf.obj U) (a b : M.val.obj U) :
    A.product U a (r • b) = r • A.product U a b := by
  unfold product
  rw [TensorProduct.tmul_smul]
  exact (((tensorModuleHomEquiv M M M A.mul).app U).hom.map_smul r _)

/-- The section-ring image is scalar multiplication of the designated unit. -/
theorem unit_apply (U : X.Opensᵒᵖ) (r : X.presheaf.obj U) :
    A.unit.val.app U r = r • A.one U := by
  change A.unit.val.app U r = r • A.unit.val.app U (1 : X.presheaf.obj U)
  have eq := (A.unit.val.app U).hom.map_smul r (1 : X.presheaf.obj U)
  simpa only [smul_eq_mul, mul_one] using eq

/-- The commutative ring axioms remaining after bilinearity of the
operations. These are the equations reflected by faithful module descent. -/
structure IsCommRing : Prop where
  /-- Associativity on every open. -/
  assoc : ∀ U (a b c : M.val.obj U),
    A.product U (A.product U a b) c = A.product U a (A.product U b c)
  /-- Commutativity on every open. -/
  comm : ∀ U (a b : M.val.obj U), A.product U a b = A.product U b a
  /-- The designated section is a left unit. -/
  one_product : ∀ U (a : M.val.obj U), A.product U (A.one U) a = a

variable (h : A.IsCommRing)

/-- Recover the commutative section ring from bilinear multiplication
and its three ring equations. The additive group is the original one. -/
def sectionCommRing (U : X.Opensᵒᵖ) : CommRing (M.val.obj U) where
  __ := inferInstanceAs (AddCommGroup (M.val.obj U))
  one := A.one U
  mul := A.product U
  mul_assoc := h.assoc U
  mul_comm := h.comm U
  one_mul := h.one_product U
  mul_one a := (h.comm U a (A.one U)).trans (h.one_product U a)
  left_distrib := A.product_add U
  right_distrib := A.add_product U
  zero_mul a := by
    change A.product U 0 a = 0
    simp only [product, TensorProduct.zero_tmul, map_zero]
  mul_zero a := by
    change A.product U a 0 = 0
    simp only [product, TensorProduct.tmul_zero, map_zero]

/-- The reconstructed section ring has the original scalar action.
This uses bilinearity, rather than imposing a scalar-compatibility premise. -/
def sectionAlgebra (U : X.Opensᵒᵖ) :
    letI := A.sectionCommRing h U
    Algebra (X.presheaf.obj U) (M.val.obj U) := by
  letI := A.sectionCommRing h U
  exact Algebra.ofModule (A.smul_product U) (A.product_smul U)

/-- The recovered scalar ring map is exactly the given linear unit map. -/
theorem sectionAlgebra_algebraMap (U : X.Opensᵒᵖ) (r : X.presheaf.obj U) :
    letI := A.sectionCommRing h U
    letI := A.sectionAlgebra h U
    algebraMap (X.presheaf.obj U) (M.val.obj U) r = A.unit.val.app U r := by
  letI := A.sectionCommRing h U
  letI := A.sectionAlgebra h U
  change r • A.one U = A.unit.val.app U r
  exact (A.unit_apply U r).symm

/-- The actual ring of sections obtained from the module operations. -/
def sectionRing (U : X.Opensᵒᵖ) : CommRingCat.{u} :=
  letI := A.sectionCommRing h U
  CommRingCat.of (M.val.obj U)

/-- The original module restriction is a ring map for the recovered
ring structure, because the two operations are natural. -/
def sectionRingMap {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    A.sectionRing h U ⟶ A.sectionRing h V := by
  letI := A.sectionCommRing h U
  letI := A.sectionCommRing h V
  exact CommRingCat.ofHom
    { toFun := M.val.map i
      map_one' := A.restrict_one i
      map_mul' := A.restrict_product i
      map_zero' := map_zero _
      map_add' := map_add _ }

/-- The recovered ring presheaf retains the original additive
restriction maps and all open sets. -/
def ringPresheaf : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj := A.sectionRing h
  map := A.sectionRingMap h
  map_id U := by
    ext a
    exact congrArg (fun f => f a) (M.val.presheaf.map_id U)
  map_comp i j := by
    ext a
    exact congrArg (fun f => f a) (M.val.presheaf.map_comp i j)

/-- The ring presheaf is a sheaf since its underlying additive
presheaf is the original module sheaf. -/
def ringSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  ⟨A.ringPresheaf h, by
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat.{u})).2
    exact (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab.{u})).1 M.isSheaf⟩

/-- The original linear unit map gives the structure morphism to the
recovered ring sheaf. Its multiplicativity is derived from bilinearity. -/
def structureMap : X.sheaf ⟶ A.ringSheaf h where
  val :=
    { app := fun U => by
        letI := A.sectionCommRing h U
        letI := A.sectionAlgebra h U
        exact CommRingCat.ofHom (algebraMap (X.presheaf.obj U) (M.val.obj U))
      naturality := by
        intro U V i
        letI := A.sectionCommRing h U
        letI := A.sectionCommRing h V
        letI := A.sectionAlgebra h U
        letI := A.sectionAlgebra h V
        ext r
        change algebraMap (X.presheaf.obj V) (M.val.obj V) (X.presheaf.map i r) =
          A.sectionRingMap h i (algebraMap (X.presheaf.obj U) (M.val.obj U) r)
        rw [A.sectionAlgebra_algebraMap h U, A.sectionAlgebra_algebraMap h V]
        exact PresheafOfModules.naturality_apply A.unit.val i r }

/-- Reconstruct the actual algebra under the structure sheaf from its
module operations and ring equations. This is the algebra-recovery step
of the multiplication-and-unit construction in Appendix B.5. -/
def sheafAlgebra : Under X.sheaf := Under.mk (A.structureMap h)

/-- The reconstructed algebra has the original module sections; this identity map is linear for the
 scalar action recovered from the unit and multiplication. -/
private def underlyingModuleHom : algebraUnderlyingModule (A.sheafAlgebra h) ⟶ M where
  val :=
    { app := fun U => ModuleCat.ofHom
        (X := (algebraUnderlyingModule (A.sheafAlgebra h)).val.obj U) (Y := M.val.obj U)
        { toFun := fun a => a
          map_add' := fun _ _ => rfl
          map_smul' := by
            intro r a
            let r' : X.presheaf.obj U := r
            let a' : M.val.obj U := a
            change A.product U (r' • A.one U) a' = r' • a'
            rw [A.smul_product, h.one_product] }
      naturality := by intro U V i; rfl }

/-- The identity on sections is also linear in the reverse direction, from the original module to
 the reconstructed algebra carrier. -/
private def underlyingModuleInv : M ⟶ algebraUnderlyingModule (A.sheafAlgebra h) where
  val :=
    { app := fun U => ModuleCat.ofHom
        (X := M.val.obj U) (Y := (algebraUnderlyingModule (A.sheafAlgebra h)).val.obj U)
        { toFun := fun a => a
          map_add' := fun _ _ => rfl
          map_smul' := by
            intro r a
            let r' : X.presheaf.obj U := r
            let a' : M.val.obj U := a
            change r' • a' = A.product U (r' • A.one U) a'
            rw [A.smul_product, h.one_product] }
      naturality := by intro U V i; rfl }

/-- The reconstructed algebra recovers the original actual module
sheaf. The comparison is the identity on all sections and restrictions. -/
def underlyingModuleIso : algebraUnderlyingModule (A.sheafAlgebra h) ≅ M where
  hom := A.underlyingModuleHom h
  inv := A.underlyingModuleInv h
  hom_inv_id := by ext U a; rfl
  inv_hom_id := by ext U a; rfl

/-- The recovery comparison on the underlying module is identity on
sections; the simp direction removes its reconstruction wrapper. -/
@[simp] theorem underlyingModuleIso_hom_app (U : X.Opensᵒᵖ)
    (a : (algebraUnderlyingModule (A.sheafAlgebra h)).val.obj U) :
    (A.underlyingModuleIso h).hom.val.app U a = a := rfl

/-- The inverse recovery comparison also retains every section. -/
@[simp] theorem underlyingModuleIso_inv_app (U : X.Opensᵒᵖ) (a : M.val.obj U) :
    (A.underlyingModuleIso h).inv.val.app U a = a := rfl

/-- Quasi-coherence of the original module implies quasi-coherence of
the reconstructed actual algebra. No algebra descent conclusion is assumed. -/
theorem isQuasiCoherentSheafAlgebra (qc : IsQuasiCoherentModule M) :
    IsQuasiCoherentSheafAlgebra (A.sheafAlgebra h) := by
  intro U
  obtain ⟨N, ⟨e⟩⟩ := qc U
  exact ⟨N, ⟨e ≪≫ (restrictFunctor U.property.fromSpec).mapIso (A.underlyingModuleIso h).symm⟩⟩

variable {N : X.Modules} (B : ModuleAlgebraOperations N) (hB : B.IsCommRing)

/-- A tensor multiplication square gives multiplication preservation
on every open, by the tensor sheaf universal property. -/
theorem map_product (m : M ⟶ N)
    (hmul : A.mul ≫ m = tensorModuleMap m m ≫ B.mul)
    (U : X.Opensᵒᵖ) (a b : M.val.obj U) :
    m.val.app U (A.product U a b) =
      B.product U (m.val.app U a) (m.val.app U b) := by
  have eq := congrArg (tensorModuleHomEquiv M M N) hmul
  rw [tensorModuleHomEquiv_comp, tensorModuleHomEquiv_map_comp] at eq
  exact congrArg (fun p : tensorPresheaf M M ⟶ N.val =>
    p.app U (a ⊗ₜ[X.presheaf.obj U] b)) eq

/-- A unit square gives preservation of the designated unit section. -/
theorem map_one (m : M ⟶ N) (hunit : A.unit ≫ m = B.unit) (U : X.Opensᵒᵖ) :
    m.val.app U (A.one U) = B.one U :=
  congrArg (fun p : unitModule X ⟶ N => p.val.app U (1 : X.presheaf.obj U)) hunit

/-- Every map preserving unit and tensor multiplication induces an
actual morphism of the recovered algebra sheaves. This retains all such
maps, including maps that are not isomorphisms. -/
def sheafAlgebraMap (m : M ⟶ N)
    (hunit : A.unit ≫ m = B.unit)
    (hmul : A.mul ≫ m = tensorModuleMap m m ≫ B.mul) :
    A.sheafAlgebra h ⟶ B.sheafAlgebra hB :=
  Under.homMk
    { val :=
        { app := fun U => by
            letI := A.sectionCommRing h U
            letI := B.sectionCommRing hB U
            exact CommRingCat.ofHom
              { toFun := m.val.app U
                map_one' := A.map_one B m hunit U
                map_mul' := A.map_product B m hmul U
                map_zero' := map_zero _
                map_add' := map_add _ }
          naturality := by
            intro U V i
            ext a
            exact PresheafOfModules.naturality_apply m.val i a } }
  (by
    change A.structureMap h ≫ _ = B.structureMap hB
    apply CategoryTheory.Sheaf.hom_ext
    ext U r
    letI := A.sectionCommRing h U
    letI := B.sectionCommRing hB U
    letI := A.sectionAlgebra h U
    letI := B.sectionAlgebra hB U
    change m.val.app U (algebraMap (X.presheaf.obj U) (M.val.obj U) r) =
      algebraMap (X.presheaf.obj U) (N.val.obj U) r
    rw [A.sectionAlgebra_algebraMap h U, B.sectionAlgebra_algebraMap hB U]
    exact congrArg (fun p : unitModule X ⟶ N => p.val.app U r) hunit)

/-- The recovered algebra map has exactly the original linear map on
sections; the simp direction removes the ring-reconstruction wrapper. -/
@[simp] theorem sheafAlgebraMap_app (m : M ⟶ N)
    (hunit : A.unit ≫ m = B.unit)
    (hmul : A.mul ≫ m = tensorModuleMap m m ≫ B.mul)
    (U : X.Opensᵒᵖ) (a : (A.sheafAlgebra h).right.val.obj U) :
    (A.sheafAlgebraMap h B hB m hunit hmul).right.val.app U a = m.val.app U a := rfl

end ModuleAlgebraOperations

/-- The operation data of an actual algebra under the structure sheaf. -/
def algebraOperations (C : Under X.sheaf) :
    ModuleAlgebraOperations (algebraUnderlyingModule C) :=
  ⟨algebraUnitMap C, algebraMulMap C⟩

/-- Reading the recovered binary operation gives the original section
ring product. This is the actual algebra comparison used in B.5. -/
theorem algebraOperations_product (C : Under X.sheaf) (U : X.Opensᵒᵖ)
    (a b : C.right.val.obj U) :
    (algebraOperations C).product U a b = a * b :=
  algebraMulMap_tmul C U a b

/-- Reading the nullary operation gives the original unit section. -/
theorem algebraOperations_one (C : Under X.sheaf) (U : X.Opensᵒᵖ) :
    (algebraOperations C).one U = (1 : C.right.val.obj U) :=
  (C.hom.val.app U).hom.map_one

/-- Every actual algebra supplies the ring equations for the module
operation reconstruction. The equations are proved from its original rings. -/
theorem algebraOperations_isCommRing (C : Under X.sheaf) :
    (algebraOperations C).IsCommRing where
  assoc U a b c := by
    let a' : C.right.val.obj U := a
    let b' : C.right.val.obj U := b
    let c' : C.right.val.obj U := c
    change (algebraOperations C).product U ((algebraOperations C).product U a' b') c' =
      (algebraOperations C).product U a' ((algebraOperations C).product U b' c')
    simp only [algebraOperations_product]
    exact mul_assoc a' b' c'
  comm U a b := by
    let a' : C.right.val.obj U := a
    let b' : C.right.val.obj U := b
    change (algebraOperations C).product U a' b' = (algebraOperations C).product U b' a'
    simp only [algebraOperations_product]
    exact mul_comm a' b'
  one_product U a := by
    let a' : C.right.val.obj U := a
    change (algebraOperations C).product U ((algebraOperations C).one U) a' = a'
    rw [algebraOperations_one, algebraOperations_product, one_mul]

/-- A linear map of the actual underlying module sheaves determines an
algebra map whenever it preserves the unit and tensor multiplication.
This is the morphism-recovery step of Appendix B.5, for all algebra maps. -/
def algebraHomOfUnitMul {C D : Under X.sheaf}
    (m : algebraUnderlyingModule C ⟶ algebraUnderlyingModule D)
    (hunit : algebraUnitMap C ≫ m = algebraUnitMap D)
    (hmul : algebraMulMap C ≫ m = tensorModuleMap m m ≫ algebraMulMap D) : C ⟶ D :=
  Under.homMk
    { val :=
        { app := fun U => CommRingCat.ofHom
            { toFun := fun a => m.val.app U a
              map_one' := by
                have eq := (algebraOperations C).map_one (algebraOperations D) m hunit U
                rw [algebraOperations_one, algebraOperations_one] at eq
                exact eq
              map_mul' := by
                intro a b
                have eq := (algebraOperations C).map_product (algebraOperations D) m hmul U a b
                rw [algebraOperations_product, algebraOperations_product] at eq
                exact eq
              map_zero' := map_zero _
              map_add' := map_add _ }
          naturality := by
            intro U V i
            ext a
            exact PresheafOfModules.naturality_apply m.val i a } }
    (by
      change (C.hom : X.sheaf ⟶ C.right) ≫ _ = (D.hom : X.sheaf ⟶ D.right)
      apply CategoryTheory.Sheaf.hom_ext
      ext U r
      exact congrArg (fun p : unitModule X ⟶ algebraUnderlyingModule D => p.val.app U r) hunit)

/-- The algebra map recovered from a linear map uses that same function
on all open sections; the simp direction removes the recovery wrapper. -/
@[simp] theorem algebraHomOfUnitMul_app {C D : Under X.sheaf}
    (m : algebraUnderlyingModule C ⟶ algebraUnderlyingModule D)
    (hunit : algebraUnitMap C ≫ m = algebraUnitMap D)
    (hmul : algebraMulMap C ≫ m = tensorModuleMap m m ≫ algebraMulMap D)
    (U : X.Opensᵒᵖ) (a : C.right.val.obj U) :
    (algebraHomOfUnitMul m hunit hmul).right.val.app U a = m.val.app U a := rfl

/-- Forgetting an actual algebra morphism preserves the unit map.
The equation is the original square under the structure sheaf. -/
theorem algebraUnderlyingMap_unit {C D : Under X.sheaf} (g : C ⟶ D) :
    algebraUnitMap C ≫ (algebraUnderlyingFunctor X).map g = algebraUnitMap D := by
  ext U r
  exact congrArg (fun f : X.sheaf ⟶ D.right => (f.val.app (op U)) r) g.w.symm

/-- Forgetting an actual algebra morphism preserves tensor
multiplication. This supplies the multiplication equation in B.5. -/
theorem algebraUnderlyingMap_mul {C D : Under X.sheaf} (g : C ⟶ D) :
    algebraMulMap C ≫ (algebraUnderlyingFunctor X).map g =
      tensorModuleMap ((algebraUnderlyingFunctor X).map g)
        ((algebraUnderlyingFunctor X).map g) ≫ algebraMulMap D := by
  apply tensorModule_hom_ext
  rw [tensorModuleHomEquiv_comp, tensorModuleHomEquiv_map_comp]
  ext1 U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  change (g.right.val.app U) ((tensorModuleHomEquiv _ _ _ (algebraMulMap C)).app U
      (a ⊗ₜ[X.presheaf.obj U] b)) =
    (tensorModuleHomEquiv _ _ _ (algebraMulMap D)).app U
      ((g.right.val.app U) a ⊗ₜ[X.presheaf.obj U] (g.right.val.app U) b)
  rw [algebraMulMap_tmul, algebraMulMap_tmul]
  exact (g.right.val.app U).hom.map_mul _ _

/-- All actual sheaf algebra maps are exactly the module maps
preserving unit and tensor multiplication. This equivalence is the
morphism input to the full-faithfulness argument of algebra descent. -/
def algebraHomEquivModuleMaps (C D : Under X.sheaf) :
    (C ⟶ D) ≃
      {m : algebraUnderlyingModule C ⟶ algebraUnderlyingModule D //
        algebraUnitMap C ≫ m = algebraUnitMap D ∧
          algebraMulMap C ≫ m = tensorModuleMap m m ≫ algebraMulMap D} where
  toFun g := ⟨(algebraUnderlyingFunctor X).map g,
    algebraUnderlyingMap_unit g, algebraUnderlyingMap_mul g⟩
  invFun m := algebraHomOfUnitMul m.val m.property.1 m.property.2
  left_inv g := by
    apply Under.UnderMorphism.ext
    apply CategoryTheory.Sheaf.hom_ext
    ext U a
    rfl
  right_inv m := by
    apply Subtype.ext
    ext U a
    rfl

/-- The actual underlying-module functor is faithful, retaining every
section map. Multiplicativity is a separate property of its image. -/
instance algebraUnderlyingFunctor_faithful : (algebraUnderlyingFunctor X).Faithful where
  map_injective := by
    intro C D f g eq
    apply Under.UnderMorphism.ext
    apply CategoryTheory.Sheaf.hom_ext
    ext U a
    exact congrArg (fun m : algebraUnderlyingModule C ⟶ algebraUnderlyingModule D =>
      m.val.app U a) eq

/-- A module isomorphism preserving the two algebra operations gives
an actual algebra isomorphism. The preservation equations for its inverse
are deduced, so no inverse-algebra certificate is required. -/
def algebraIsoOfUnitMul {C D : Under X.sheaf}
    (e : algebraUnderlyingModule C ≅ algebraUnderlyingModule D)
    (hunit : algebraUnitMap C ≫ e.hom = algebraUnitMap D)
    (hmul : algebraMulMap C ≫ e.hom = tensorModuleMap e.hom e.hom ≫ algebraMulMap D) :
    C ≅ D := by
  have hunitInv : algebraUnitMap D ≫ e.inv = algebraUnitMap C := by
    rw [← hunit, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hmulInv : algebraMulMap D ≫ e.inv =
      tensorModuleMap e.inv e.inv ≫ algebraMulMap C := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hmul,
      ← Category.assoc, ← tensorModuleMap_comp, Iso.inv_hom_id,
      tensorModuleMap_id, Category.id_comp]
  refine
    { hom := algebraHomOfUnitMul e.hom hunit hmul
      inv := algebraHomOfUnitMul e.inv hunitInv hmulInv
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (algebraUnderlyingFunctor X).map_injective
    change e.hom ≫ e.inv = 𝟙 _
    exact e.hom_inv_id
  · apply (algebraUnderlyingFunctor X).map_injective
    change e.inv ≫ e.hom = 𝟙 _
    exact e.inv_hom_id

/-- Direct image sends the unit operation through the canonical map
from the base structure sheaf to the pushed-forward structure sheaf. -/
theorem algebraUnitMap_pushforward {Y : Scheme.{u}} (f : Y ⟶ X) (C : Under Y.sheaf) :
    algebraUnitMap ((pushforwardAlgebra f).obj C) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward f).map (algebraUnitMap C) := by
  ext U r
  rfl

/-- Direct image multiplication is the original multiplication after
the canonical pushforward tensor comparison. The equation is fixed on
the actual section products before passing to adjunction mates. -/
theorem algebraMulMap_pushforward {Y : Scheme.{u}} (f : Y ⟶ X) (C : Under Y.sheaf) :
    algebraMulMap ((pushforwardAlgebra f).obj C) =
      pushforwardTensorMap f (algebraUnderlyingModule C) (algebraUnderlyingModule C) ≫
        (Scheme.Modules.pushforward f).map (algebraMulMap C) := by
  apply tensorModule_hom_ext
  rw [tensorModuleHomEquiv_comp]
  change tensorModuleHomEquiv _ _ _ (algebraMulMap ((pushforwardAlgebra f).obj C)) =
    tensorModuleHomEquiv ((Scheme.Modules.pushforward f).obj (algebraUnderlyingModule C))
      ((Scheme.Modules.pushforward f).obj (algebraUnderlyingModule C)) _
      (pushforwardTensorMap f (algebraUnderlyingModule C) (algebraUnderlyingModule C)) ≫ _
  rw [pushforwardTensorMap_homEquiv]
  ext1 U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  let a' : C.right.val.obj ((TopologicalSpace.Opens.map f.base).op.obj U) := a
  let b' : C.right.val.obj ((TopologicalSpace.Opens.map f.base).op.obj U) := b
  change (tensorModuleHomEquiv _ _ _ (algebraMulMap ((pushforwardAlgebra f).obj C))).app U
      (a' ⊗ₜ[X.presheaf.obj U] b') =
    (tensorModuleHomEquiv _ _ _ (algebraMulMap C)).app
      ((TopologicalSpace.Opens.map f.base).op.obj U)
      (a' ⊗ₜ[Y.presheaf.obj ((TopologicalSpace.Opens.map f.base).op.obj U)] b')
  rw [algebraMulMap_tmul, algebraMulMap_tmul]


end

end SHIGURE.SchemeDescent
