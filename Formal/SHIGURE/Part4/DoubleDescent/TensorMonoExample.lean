import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoLaws
import Formal.SHIGURE.Part2.Families.SchemeLawExamples

/-! # Zero and full domains of the tensor unit in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.TensorMono.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
open RealizationFamilies.SchemeLawExamples
open scoped ZeroObject

/-- The actual module of inputs of a nullary tensor operation. -/
abbrev line := unitModule (Spec (CommRingCat.of ℤ))

/-- The zero and identity sections are distinguished by the written Law. -/
theorem nonzero : 𝟙 line ≠ 0 := by
  intro h
  apply identitySection_not_satisfiesSchemeLaws
  rw [h]
  exact zeroSection_satisfiesSchemeLaws

/-- The identity embeds the line but the zero endomorphism does not. -/
theorem mono_contrast : Mono (𝟙 line) ∧ ¬ Mono (0 : line ⟶ line) := by
  refine ⟨inferInstance, fun h => nonzero ?_⟩
  apply (cancel_mono (0 : line ⟶ line)).mp
  simp

/-- The two domains give a strict inclusion detected by the quotient. -/
theorem inclusion_contrast :
    Subobject.mk (0 : (0 : (Spec (CommRingCat.of ℤ)).Modules) ⟶ line) ≤ Subobject.mk (𝟙 line) ∧
    ¬ Subobject.mk (𝟙 line) ≤ Subobject.mk (0 : (0 : (Spec (CommRingCat.of ℤ)).Modules) ⟶ line) := by
  constructor
  · rw [subobject_iff, zero_comp]
  · intro h
    obtain ⟨d, hd⟩ := (factor_iff _ _).mpr ((subobject_iff _ _).mp h)
    exact nonzero (hd.symm.trans comp_zero)

/-- The zero domain is quasi-coherent, by presentation as the cokernel
of the identity of the rank-one carrier. -/
private theorem zero_qc :
    IsQuasiCoherentModule (0 : (Spec (CommRingCat.of ℤ)).Modules) :=
  IsQuasiCoherentModule.ofIso (isZero_cokernel_of_epi (𝟙 line)).isoZero
    (IsQuasiCoherentModule.cokernel (𝟙 line)
      (RealizationFamilies.unitModule_isQuasiCoherent _)
      (RealizationFamilies.unitModule_isQuasiCoherent _))

universe v
variable (U : FppfCover.{0,v} (Spec (CommRingCat.of ℤ)))

/-- The same failure of monicity is detected on any cover. -/
theorem local_mono_contrast :
    (∀ a, Mono ((Scheme.Modules.pullback (U.f a)).map (𝟙 line))) ∧
    ¬ ∀ a, Mono ((Scheme.Modules.pullback (U.f a)).map (0 : line ⟶ line)) := by
  have qc : IsQuasiCoherentModule line := RealizationFamilies.unitModule_isQuasiCoherent _
  exact ⟨(mono_iff U qc qc _).mp mono_contrast.1,
    fun h => mono_contrast.2 ((mono_iff U qc qc _).mpr h)⟩

/-- On any fppf cover the full domain still cannot be included in the
zero domain on all charts. -/
theorem local_inclusion_contrast :
    let qc : IsQuasiCoherentModule line := RealizationFamilies.unitModule_isQuasiCoherent _
    let bot := localSubobject U zero_qc qc 0
    let top := localSubobject U qc qc (𝟙 line)
    (∀ a, bot a ≤ top a) ∧ ¬ ∀ a, top a ≤ bot a := by
  have qc : IsQuasiCoherentModule line := RealizationFamilies.unitModule_isQuasiCoherent _
  exact ⟨(subobject_iff_cover U zero_qc qc qc 0 (𝟙 line)).mp inclusion_contrast.1,
    fun h => inclusion_contrast.2 ((subobject_iff_cover U qc qc zero_qc (𝟙 line) 0).mpr h)⟩

end SHIGURE.TensorMono.Example
