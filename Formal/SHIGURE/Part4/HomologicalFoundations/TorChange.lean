import Formal.SHIGURE.Part4.HomologicalFoundations.TorExact

/-!
# Change of resolution for the Tor sequence of C.3

Implementation notes. Naturality of the homology boundary for a chain lift
gives naturality in the resolved variable as well as independence of the
resolution. No tensor factor needs to be flat for this argument.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory HomologicalComplex MonoidalCategory

universe u
variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R}
  (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {S : ShortComplex (ModuleCat.{u} R)}

/-- The diagram of coefficient sequences induced by a chain comparison. -/
def changeSequence (g : P.complex ⟶ Q.complex) (S : ShortComplex (ModuleCat.{u} R)) :
    sequence P S ⟶ sequence Q S where
  τ₁ := ((tensor S.X₁).mapHomologicalComplex _).map g
  τ₂ := ((tensor S.X₂).mapHomologicalComplex _).map g
  τ₃ := ((tensor S.X₃).mapHomologicalComplex _).map g
  comm₁₂ := by
    ext i : 1
    exact (whisker_exchange (g.f i) S.f).symm
  comm₂₃ := by
    ext i : 1
    exact (whisker_exchange (g.f i) S.g).symm

/-- C.3, naturality of the connecting homomorphism in the resolved variable. -/
theorem delta_first (f : X ⟶ Y) (h : S.ShortExact) (n : ℕ) :
    delta P h n ≫ ((Tor' (ModuleCat.{u} R) n).map f).app S.X₁ =
      ((Tor' (ModuleCat.{u} R) (n+1)).map f).app S.X₃ ≫ delta Q h n := by
  let g := ProjectiveResolution.lift f P Q
  have hδ : boundary P h n ≫ homologyMap (((tensor S.X₁).mapHomologicalComplex _).map g) n =
      homologyMap (((tensor S.X₃).mapHomologicalComplex _).map g) (n+1) ≫ boundary Q h n :=
    HomologySequence.δ_naturality (changeSequence P Q g S) (sequence_exact P h)
      (sequence_exact Q h) (n+1) n (by simp)
  rw [← cancel_mono (torIso Q S.X₁ n).hom, Category.assoc, Category.assoc,
    torIso_first f P Q, ← Category.assoc, delta_hom, delta_hom, Category.assoc,
    hδ, ← Category.assoc, ← torIso_first f P Q, Category.assoc]

/-- C.3, after the canonical Tor identifications any two resolutions give
literally the same connecting homomorphism. -/
theorem delta_independent (Q' : ProjectiveResolution X) (h : S.ShortExact) (n : ℕ) :
    delta P h n = delta Q' h n := by
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
    Category.id_comp] using delta_first P Q' (𝟙 X) h n

end SHIGURE.DerivedTensor
