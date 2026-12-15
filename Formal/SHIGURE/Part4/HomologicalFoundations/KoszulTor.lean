import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulRegular
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulAugment
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulTensor

/-!
# Koszul homology and the regular-sequence criterion for Tor (C.3, 12.9)

Implementation notes. Use the tensor comparison to compute the homology of
the actual tensor complex. Over the ring, the augmentation supplies the
projective resolution used by the first-variable derived functor.
-/

noncomputable section
namespace SHIGURE.Koszul
open CategoryTheory RingTheory.Sequence DerivedTensor

universe u
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (rs : List R)

/-- The tensor complex of Lemma C.3, with homological grading. -/
abbrev tensorComplex :=
  ((tensor M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (koszul (ModuleCat.of R R) rs).complex

/-- C.3, degree zero of the tensor complex, even without regularity. -/
def tensorHomologyZero : (tensorComplex M rs).homology 0 ≅
    ModuleCat.of R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) :=
  (HomologicalComplex.homologyFunctor _ _ 0).mapIso (tensorIso M rs) ≪≫ homologyZero M rs

/-- C.3, positive-degree vanishing after tensoring with M. -/
theorem tensor_vanish (h : IsWeaklyRegular M rs) (n : ℕ) :
    Limits.IsZero ((tensorComplex M rs).homology (n+1)) := by
  apply Limits.IsZero.of_iso _ ((HomologicalComplex.homologyFunctor _ _ (n+1)).mapIso
    (tensorIso M rs))
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (exactAt_succ M rs h n)

/-- The terms of the ring Koszul complex are free, regardless of regularity. -/
theorem free_terms (n : ℕ) : Module.Free R ((koszul (ModuleCat.of R R) rs).complex.X n) := by
  change Module.Free R ((koszul (ModuleCat.of R R) rs).X n)
  induction rs using List.reverseRecOn generalizing n with
  | nil =>
    cases n
    · exact inferInstanceAs (Module.Free R R)
    · exact inferInstanceAs (Module.Free R PUnit.{u+1})
  | append_singleton rs r ih =>
    rw [koszul_append]
    cases n with
    | zero => exact ih 0
    | succ n =>
      let K := koszul (ModuleCat.of R R) rs
      letI := ih n
      letI := ih (n+1)
      exact inferInstanceAs (Module.Free R (K.X (n+1) × K.X n))

/-- The augmentation is a quasi-isomorphism under the hypothesis of C.3. -/
theorem augmentation_quasiIso (h : IsWeaklyRegular M rs) : QuasiIso (augmentation M rs) :=
  ⟨fun n => by
    cases n
    · exact augmentation_zero M rs
    · rw [quasiIsoAt_iff_exactAt']
      · apply exactAt_succ M rs h
      · apply ChainComplex.exactAt_succ_single_obj⟩

private def augmentedResolution (h : IsWeaklyRegular R rs) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R))) :=
    { complex := (koszul (ModuleCat.of R R) rs).complex
      projective := fun n => by
        letI := free_terms rs n
        infer_instance
      π := augmentation (ModuleCat.of R R) rs
      quasiIso := augmentation_quasiIso (ModuleCat.of R R) rs h }

/-- The resolution of the quotient used in the proof of Theorem 12.9. -/
def quotientResolution (h : IsWeaklyRegular R rs) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.ofList rs)) := by
  have e : Ideal.ofList rs = (Ideal.ofList rs • ⊤ : Submodule R R) :=
    (Ideal.mul_top _).symm
  rw [e]
  exact augmentedResolution rs h

/-- Theorem 12.9, the regular-sequence sufficient condition for all positive Tor. -/
theorem tor_vanish (hR : IsWeaklyRegular R rs) (hM : IsWeaklyRegular M rs) (n : ℕ) :
    Limits.IsZero (tor (ModuleCat.of R (R ⧸ Ideal.ofList rs)) M (n+1)) := by
  have e : Ideal.ofList rs = (Ideal.ofList rs • ⊤ : Submodule R R) :=
    (Ideal.mul_top _).symm
  rw [e]
  exact Limits.IsZero.of_iso (tensor_vanish M rs hM n)
    (torIso (augmentedResolution rs hR) M (n+1))

end SHIGURE.Koszul
