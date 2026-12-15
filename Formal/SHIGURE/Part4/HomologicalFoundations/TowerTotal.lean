import Formal.SHIGURE.Part4.HomologicalFoundations.TowerSequence
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Prod

/-!
# Total complex for a countable tower of cochain complexes (C.4, (13.3))

Implementation notes. Use the given tower of cochain maps directly, so the
adjacent squares used by `Tower.prodMap_phi` come from the cochain map law.
The two columns are totalized in coordinates rather than via abstract
biproducts to keep both the sign in (13.3) and the inclusion of compatible
families computational. The only transport identifies q with (q + 1) - 1.
No surjectivity assumption enters the construction or its naturality.
-/

noncomputable section
namespace SHIGURE.CountableTower.Tower

open CategoryTheory
universe u v

variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- C.4, apply the tower construction in each cochain degree. -/
def degreeTower (q : ℤ) : Tower.{u,v} R where
  obj n := (D n).X q
  step n := ((r n).f q).hom

/-- C.4, the horizontal differential is a morphism of module towers. -/
def degreeD (i j : ℤ) : degreeTower D r i ⟶ degreeTower D r j where
  app n := ((D n).d i j).hom
  comm n x := ConcreteCategory.congr_hom ((r n).comm i j) x

/-- (13.3), the differential on the product of all stages. -/
abbrev productD (i j : ℤ) := prodMap (degreeD D r i j)

/-- API for the product differential, evaluated at a stage. -/
theorem productD_apply (i j : ℤ) (x : (degreeTower D r i).Sections) (n : ℕ) :
    productD D r i j x n = (D n).d i j (x n) := rfl

/-- C.4, consecutive product differentials vanish componentwise. -/
theorem productD_squared (i j k : ℤ) (x : (degreeTower D r i).Sections) :
    productD D r j k (productD D r i j x) = 0 :=
  funext fun n => ConcreteCategory.congr_hom ((D n).d_comp_d i j k) (x n)

/-- (13.3), the full product cochain complex P. -/
def productComplex : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of R (degreeTower D r i).Sections)
    (fun i => ModuleCat.ofHom (productD D r i (i+1)))
    fun i => ModuleCat.hom_ext (LinearMap.ext (productD_squared D r i (i+1) (i+1+1)))

/-- API identifying the product complex differential with the stagewise map. -/
theorem productComplex_d (i : ℤ) :
    (productComplex D r).d i (i+1) = ModuleCat.ofHom (productD D r i (i+1)) :=
  CochainComplex.of_d _ _ _ i

/-- (13.3), the shift difference Φ as a cochain endomorphism of P. -/
def phiComplex : productComplex D r ⟶ productComplex D r :=
  CochainComplex.ofHom _ _ _ _ _ _ (fun i => ModuleCat.ofHom (degreeTower D r i).phi)
    fun i => ModuleCat.hom_ext (prodMap_phi (degreeD D r i (i+1)))

/-- API giving the C.4 shift difference in every degree of P. -/
theorem phiComplex_f (i : ℤ) :
    (phiComplex D r).f i = ModuleCat.ofHom (degreeTower D r i).phi := rfl

/-- C.4, take the kernel of Φ degreewise, with the induced differentials. -/
def limitComplex : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of R (degreeTower D r i).L)
    (fun i => ModuleCat.ofHom (mapL (degreeD D r i (i+1))))
    fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (productD_squared D r i (i+1) (i+1+1) x.val))

/-- API for the differential of compatible families. -/
theorem limitComplex_d (i : ℤ) :
    (limitComplex D r).d i (i+1) = ModuleCat.ofHom (mapL (degreeD D r i (i+1))) :=
  CochainComplex.of_d _ _ _ i

/-- API for transporting product elements along equal degree indices. -/
def reindexSections {i j : ℤ} (h : i = j) :
    (degreeTower D r i).Sections →ₗ[R] (degreeTower D r j).Sections := by
  subst j
  exact LinearMap.id

/-- API for (13.3), applying Φ then reindexing commutes with the differential. -/
theorem reindex_phi_d {i j k l : ℤ} (h : i = k) (g : j = l)
    (x : (degreeTower D r i).Sections) :
    productD D r k l (reindexSections D r h ((degreeTower D r i).phi x)) =
      reindexSections D r g ((degreeTower D r j).phi (productD D r i j x)) := by
  subst k l
  exact DFunLike.congr_fun (prodMap_phi (degreeD D r i j)) x

/-- (13.3), the two contributions to total degree q. -/
abbrev TotalDegree (q : ℤ) :=
  (degreeTower D r q).Sections × (degreeTower D r (q-1)).Sections

/-- (13.3), the differential on the direct sum of the two columns. -/
def totalD (q : ℤ) : TotalDegree D r q →ₗ[R] TotalDegree D r (q+1) :=
  let fst := LinearMap.fst R (degreeTower D r q).Sections (degreeTower D r (q-1)).Sections
  let snd := LinearMap.snd R (degreeTower D r q).Sections (degreeTower D r (q-1)).Sections
  ((productD D r q (q+1)).comp fst).prod
    (((reindexSections D r (add_sub_cancel_right q 1).symm).comp
      ((degreeTower D r q).phi.comp fst)) - (productD D r (q-1) (q+1-1)).comp snd)

/-- (13.3), the coordinate formula with the negative second differential. -/
theorem totalD_apply (q : ℤ) (x : TotalDegree D r q) :
    totalD D r q x =
      (productD D r q (q+1) x.1,
        reindexSections D r (add_sub_cancel_right q 1).symm ((degreeTower D r q).phi x.1) -
          productD D r (q-1) (q+1-1) x.2) := rfl

/-- C.4, the two cross terms in the square of (13.3) cancel. -/
theorem totalD_squared (q : ℤ) (x : TotalDegree D r q) :
    totalD D r (q+1) (totalD D r q x) = 0 := by
  rw [totalD_apply, totalD_apply]
  dsimp only
  rw [map_sub, productD_squared, productD_squared, sub_zero,
    reindex_phi_d D r (add_sub_cancel_right q 1).symm (add_sub_cancel_right (q+1) 1).symm,
    sub_self, Prod.mk_zero_zero]

/-- C.4, the derived inverse limit model of (13.3). -/
def totalComplex : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun q => ModuleCat.of R (TotalDegree D r q))
    (fun q => ModuleCat.ofHom (totalD D r q))
    fun q => ModuleCat.hom_ext (LinearMap.ext (totalD_squared D r q))

/-- API connecting the total complex differential with (13.3). -/
theorem totalComplex_d (q : ℤ) :
    (totalComplex D r).d q (q+1) = ModuleCat.ofHom (totalD D r q) :=
  CochainComplex.of_d _ _ _ q

/-- The first projection in (13.3) is a cochain map to the product. -/
def totalFst : totalComplex D r ⟶ productComplex D r :=
  CochainComplex.ofHom _ _ _ _ _ _
    (fun q => ModuleCat.ofHom (LinearMap.fst R (degreeTower D r q).Sections
      (degreeTower D r (q-1)).Sections)) fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Comparison in Theorem 13.5, defined even for non-surjective towers. -/
def limitToTotal : limitComplex D r ⟶ totalComplex D r :=
  CochainComplex.ofHom _ _ _ _ _ _
    (fun q => ModuleCat.ofHom ((degreeTower D r q).L.subtype.prod
      (0 : (degreeTower D r q).L →ₗ[R] (degreeTower D r (q-1)).Sections))) fun q => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change totalD D r q (x.val, 0) = (productD D r q (q+1) x.val, 0)
        have hx : (degreeTower D r q).phi x.val = 0 := x.property
        rw [totalD_apply]
        dsimp only
        rw [hx, map_zero, map_zero, sub_zero]

/-- API identifying the comparison on compatible families in every degree. -/
theorem limitToTotal_apply (q : ℤ) (x : (degreeTower D r q).L) :
    (limitToTotal D r).f q x = (x.val, (0 : (degreeTower D r (q-1)).Sections)) := rfl

section Naturality

variable (E : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (s : ∀ n, E (n+1) ⟶ E n)
  (f : ∀ n, D n ⟶ E n) (hf : ∀ n, r n ≫ f n = f (n+1) ≫ s n)

/-- C.4, take the given morphism of towers in each degree. -/
def degreeMap (q : ℤ) : degreeTower D r q ⟶ degreeTower E s q where
  app n := ((f n).f q).hom
  comm n x := ConcreteCategory.congr_hom
    (congrArg (fun g : D (n+1) ⟶ E n => g.f q) (hf n)) x

/-- API for the product square induced by a tower morphism. -/
theorem degreeMap_d (i j : ℤ) (x : (degreeTower D r i).Sections) :
    productD E s i j (prodMap (degreeMap D r E s f hf i) x) =
      prodMap (degreeMap D r E s f hf j) (productD D r i j x) :=
  funext fun n => ConcreteCategory.congr_hom ((f n).comm i j) (x n)

/-- API for the shifted column of (13.3) under tower morphisms. -/
theorem degreeMap_phi {i j : ℤ} (h : i = j) (x : (degreeTower D r i).Sections) :
    prodMap (degreeMap D r E s f hf j)
      (reindexSections D r h ((degreeTower D r i).phi x)) =
    reindexSections E s h
      ((degreeTower E s i).phi (prodMap (degreeMap D r E s f hf i) x)) := by
  subst j
  exact DFunLike.congr_fun (prodMap_phi (degreeMap D r E s f hf i)) x

/-- C.4, the induced cochain map on compatible families. -/
def limitComplexMap : limitComplex D r ⟶ limitComplex E s :=
  CochainComplex.ofHom _ _ _ _ _ _
    (fun q => ModuleCat.ofHom (mapL (degreeMap D r E s f hf q)))
    fun q => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (degreeMap_d D r E s f hf q (q+1) x.val))

/-- (13.3), a tower map acts on each of the two columns. -/
def totalDegreeMap (q : ℤ) : TotalDegree D r q →ₗ[R] TotalDegree E s q :=
  (prodMap (degreeMap D r E s f hf q)).prodMap (prodMap (degreeMap D r E s f hf (q-1)))

/-- (13.3), the induced maps commute with the signed total differentials. -/
theorem totalDegreeMap_d (q : ℤ) (x : TotalDegree D r q) :
    totalD E s q (totalDegreeMap D r E s f hf q x) =
      totalDegreeMap D r E s f hf (q+1) (totalD D r q x) := by
  simp only [totalD_apply, totalDegreeMap, LinearMap.prodMap_apply, map_sub,
    degreeMap_d, degreeMap_phi]

/-- (13.3), the cochain map on derived inverse limit models. -/
def totalComplexMap : totalComplex D r ⟶ totalComplex E s :=
  CochainComplex.ofHom _ _ _ _ _ _
    (fun q => ModuleCat.ofHom (totalDegreeMap D r E s f hf q))
    fun q => ModuleCat.hom_ext (LinearMap.ext (totalDegreeMap_d D r E s f hf q))

/-- Theorem 13.5, naturality of the comparison map before testing for a quasi-isomorphism. -/
theorem limitToTotal_natural :
    limitToTotal D r ≫ totalComplexMap D r E s f hf =
      limitComplexMap D r E s f hf ≫ limitToTotal E s := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change totalDegreeMap D r E s f hf q (x.val, 0) =
    (prodMap (degreeMap D r E s f hf q) x.val, 0)
  simp only [totalDegreeMap, LinearMap.prodMap_apply, map_zero]

end Naturality
end SHIGURE.CountableTower.Tower
