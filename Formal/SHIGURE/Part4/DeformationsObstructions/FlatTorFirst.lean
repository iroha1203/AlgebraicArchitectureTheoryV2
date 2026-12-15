import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorHomology

/-!
# Flat base change in the resolved variable (Theorem 12.9)

The extension of a chain lift is itself a lift of the extended map.
Using this lift on the target side makes the tensor comparison commute
degreewise, before passing to the canonical Tor objects.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] {X Y : ModuleCat.{u} R}

/-- The chain comparison of Theorem 12.9 respects every chain map between
the resolutions, in particular a lift of a map in the first variable. -/
theorem complexIso_first (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (g : P.complex ⟶ Q.complex) (M : ModuleCat.{u} R) :
    ((extend R S).mapHomologicalComplex _).map (((tensor M).mapHomologicalComplex _).map g) ≫
        (complexIso S Q M).hom =
      (complexIso S P M).hom ≫
        ((tensor ((extend R S).obj M)).mapHomologicalComplex _).map
          (((extend R S).mapHomologicalComplex _).map g) := by
  ext i : 1
  exact distribute_first S (g.f i) M

/-- For a flat change of ring in Theorem 12.9, the Tor comparison commutes
with a homomorphism of the resolved modules for any two resolutions. -/
theorem torChange_first (f : X ⟶ Y) (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (M : ModuleCat.{u} R) (n : ℕ) :
    (extend R S).map (((Tor' (ModuleCat.{u} R) n).map f).app M) ≫
        (torChange S Q M n).hom =
      (torChange S P M n).hom ≫
        ((Tor' (ModuleCat.{u} S) n).map ((extend R S).map f)).app ((extend R S).obj M) := by
  let g := ProjectiveResolution.lift f P Q
  let g' : (resolved S P).complex ⟶ (resolved S Q).complex :=
    ((extend R S).mapHomologicalComplex _).map g
  have hg' : g'.f 0 ≫ (resolved S Q).π.f 0 =
      (resolved S P).π.f 0 ≫ (extend R S).map f := by
    rw [resolved_zero, resolved_zero]
    exact ((extend R S).map_commSq (CommSq.mk (ProjectiveResolution.lift_commutes_zero f P Q))).w
  have h₁ := (extend R S).map_commSq (CommSq.mk (torIso_first f P Q M n))
  have h₂ := CommSq.mk (homologyIso_natural S (((tensor M).mapHomologicalComplex _).map g) n)
  have h₃ := (homologyFunctor (ModuleCat.{u} S) (ComplexShape.down ℕ) n).map_commSq
    (CommSq.mk (complexIso_first S P Q g M))
  have h₄ := (CommSq.mk (ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    ((extend R S).map f) (resolved S P) (resolved S Q) g' hg'
    (tensor ((extend R S).obj M)) n)).vert_inv
  exact (h₁.vert_comp (h₂.vert_comp (h₃.vert_comp h₄))).w

/-- The flat comparison of (12.4) gives the same isomorphism on Tor
for all choices of projective resolution of the first module. -/
theorem torChange_independent (P Q : ProjectiveResolution X) (M : ModuleCat.{u} R) (n : ℕ) :
    torChange S P M n = torChange S Q M n := by
  apply Iso.ext
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id] using torChange_first S (𝟙 X) Q P M n

end SHIGURE.DerivedTensor.FlatChange
