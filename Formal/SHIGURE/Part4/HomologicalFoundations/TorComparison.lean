import Formal.SHIGURE.Part4.HomologicalFoundations.TorModel

/-!
# Resolution independence in Appendix C.3

Implementation notes. Comparison works for arbitrary lifts of the identity
and does not require a tensor factor to be flat. The homotopy of two lifts
uses the corrected difference in each degree, as in ProjectiveResolution's
liftHomotopyZeroSucc. Its compatibility with the canonical derived functor
fixes the isomorphism on homology.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R}
  {P : ProjectiveResolution X} {Q : ProjectiveResolution Y}

/-- Any two lifts of the same map induce the same map on the homology
of the tensor complex in C.3. -/
theorem lift_independent (f : X ⟶ Y) (g h : P.complex ⟶ Q.complex)
    (hg : g ≫ Q.π = P.π ≫ (ChainComplex.single₀ _).map f)
    (hh : h ≫ Q.π = P.π ≫ (ChainComplex.single₀ _).map f)
    (M : ModuleCat.{u} R) (n : ℕ) :
    homologyMap (((tensor M).mapHomologicalComplex _).map g) n =
      homologyMap (((tensor M).mapHomologicalComplex _).map h) n :=
  ((tensor M).mapHomotopy (ProjectiveResolution.liftHomotopy f g h hg hh)).homologyMap_eq n

/-- C.3, any lift of the identity is a homotopy equivalence, with inverse
constructed by lifting in the opposite direction. -/
def comparison {Q : ProjectiveResolution X} (g : P.complex ⟶ Q.complex)
    (hg : g ≫ Q.π = P.π) : HomotopyEquiv P.complex Q.complex where
  hom := g
  inv := ProjectiveResolution.lift (𝟙 X) Q P
  homotopyHomInvId := by
    apply ProjectiveResolution.liftHomotopy (𝟙 X) <;> simp [hg]
  homotopyInvHomId := by
    apply ProjectiveResolution.liftHomotopy (𝟙 X) <;> simp [hg]

/-- C.3, the derived tensor complexes retain the homotopy equivalence. -/
def modelEquiv {Q : ProjectiveResolution X} (g : P.complex ⟶ Q.complex)
    (hg : g ≫ Q.π = P.π) (M : ModuleCat.{u} R) :
    HomotopyEquiv (model P M) (model Q M) :=
  (tensor M).mapHomotopyEquiv (comparison g hg)

/-- C.3, the induced isomorphism agrees with the two canonical identifications
with Tor, so changing the chosen lift leaves the comparison unchanged. -/
theorem modelEquiv_torIso {Q : ProjectiveResolution X} (g : P.complex ⟶ Q.complex)
    (hg : g ≫ Q.π = P.π) (M : ModuleCat.{u} R) (n : ℕ) :
    (torIso P M n).hom ≫ ((modelEquiv g hg M).toHomologyIso n).hom =
      (torIso Q M n).hom := by
  have h₀ : g.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 X := by
    erw [Category.comp_id]
    exact HomologicalComplex.congr_hom hg 0
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (𝟙 X) P Q g h₀ (tensor M) n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h.symm

/-- The explicit free resolution of C.3 computes the same derived tensor as
every projective resolution, via an actual comparison of augmented chains. -/
def freeModelEquiv (P : ProjectiveResolution X) (M : ModuleCat.{u} R) :
    HomotopyEquiv (model (resolution X) M) (model P M) :=
  modelEquiv (ProjectiveResolution.lift (𝟙 X) (resolution X) P)
    (by simp) M

end SHIGURE.DerivedTensor
