import Formal.SHIGURE.Part3.QuotientsSymmetry.QuotientRepairs

/-! # Sequential quotients with their descended observations

Chapter 9.2 takes the image of a new requirement on the first quotient. The
projection to the join quotient is a repair of that image, so its existence
gives the observation bound needed for the second quotient. Theorem 9.5 then
compares the two actual repairs over the original system.
-/

universe u

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

variable {E O : Type u} (A : UnarySystem E O)
    (θ : OperationCongruence A) (R' : A.State → A.State → Prop)
    (hθ : θ ≤ observationCongruence A) (hR : generated A R' ≤ observationCongruence A)

include hθ hR

/-- The join quotient viewed from the first quotient. The two observation bounds of §9.2
make this projection a semantic repair of the image requirement. -/
private def joinRepairOnQuotient :
    QuotientRepair (θ.quotientSystem hθ) (quotientRequirement A θ R') where
  target := (θ ⊔ generated A R').quotientSystem (sup_le hθ hR)
  q :=
    { toFun := Quotient.map' id (fun _ _ h => (show θ ≤ θ ⊔ generated A R' from le_sup_left) h)
      operation_comm := fun e z => by
        induction z using Quotient.inductionOn with
        | h x => rfl
      observe_comm := fun z => by
        induction z using Quotient.inductionOn with
        | h x => rfl }
  surjective := by
    intro z
    induction z using Quotient.inductionOn with
    | h x => exact ⟨Quotient.mk θ.toSetoid x, rfl⟩
  identifies := by
    rintro _ _ ⟨x, y, h, rfl, rfl⟩
    exact Quotient.sound ((show generated A R' ≤ θ ⊔ generated A R' from le_sup_right)
      (requirement_le_generated A R' x y h))

/-- Chapter 9.2: the image requirement is repairable for the first quotient's descended readout. -/
theorem two_stage_image_request_repairable :
    generated (θ.quotientSystem hθ) (quotientRequirement A θ R') ≤
      observationCongruence (θ.quotientSystem hθ) :=
  (quotientRepair_nonempty_iff _ _).1 ⟨joinRepairOnQuotient A θ R' hθ hR⟩

/-- The two projections of §9.2 compose to a repair of the additional request on original states. -/
def twoStageObservedRepair : QuotientRepair A R' :=
  let γ := generated (θ.quotientSystem hθ) (quotientRequirement A θ R')
  let hγ : γ ≤ observationCongruence (θ.quotientSystem hθ) :=
    two_stage_image_request_repairable A θ R' hθ hR
  { target := γ.quotientSystem hγ
    q := θ.quotientMap hθ ≫ γ.quotientMap hγ
    surjective := (γ.quotientMap_surjective hγ).comp (θ.quotientMap_surjective hθ)
    identifies := fun x y h => Quotient.sound
      (requirement_le_generated (θ.quotientSystem hθ) (quotientRequirement A θ R')
        _ _ ⟨x, y, h, rfl, rfl⟩) }

/-- Chapter 9.2: the calculated kernel of the composite observed repair is the join. -/
theorem two_stage_observed_kernel :
    (twoStageObservedRepair A θ R' hθ hR).kernel = θ ⊔ generated A R' := by
  let Q := twoStageObservedRepair A θ R' hθ hR
  let D := joinRepairOnQuotient A θ R' hθ hR
  apply le_antisymm
  · intro x y h
    have hxy := Quotient.exact ((Q.kernel_iff x y).1 h)
    exact Quotient.exact (D.kernel_mem_interval.1 hxy)
  · apply sup_le _ Q.kernel_mem_interval.1
    intro x y h
    let γ := generated (θ.quotientSystem hθ) (quotientRequirement A θ R')
    exact congrArg (Quotient.mk γ.toSetoid) (Quotient.sound h)

/-- Chapter 9.2: the semantic isomorphism from the twice-descended system to the join
quotient is uniquely determined over the original states. Its two arrows preserve all
named operations and the original observation sort. -/
theorem two_stage_observed_quotient_iso :
    ∃! f : (generated (θ.quotientSystem hθ) (quotientRequirement A θ R')).quotientSystem
        (two_stage_image_request_repairable A θ R' hθ hR) ≅
        (θ ⊔ generated A R').quotientSystem (sup_le hθ hR),
      ∀ x : A.State, f.hom.toFun (Quotient.mk _ (Quotient.mk θ.toSetoid x)) =
        Quotient.mk (θ ⊔ generated A R').toSetoid x := by
  let Q := twoStageObservedRepair A θ R' hθ hR
  let J : RepairInterval A R' := ⟨θ ⊔ generated A R', le_sup_right, sup_le hθ hR⟩
  let D := canonicalRepair A R' J
  obtain ⟨i⟩ := (QuotientRepair.iso_iff_kernel_eq Q D).2
    ((two_stage_observed_kernel A θ R' hθ hR).trans (canonicalRepair_kernel A R' J).symm)
  let F : QuotientRepair A R' ⥤ UnarySystem E O :=
    { obj := fun q => q.target
      map := fun f => f.map
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨F.mapIso i, i.hom.over, ?_⟩
  intro f hf
  apply Iso.ext
  apply UnarySystem.Hom.ext
  funext z
  obtain ⟨x, rfl⟩ := Q.surjective z
  exact (hf x).trans (i.hom.over x).symm

end SHIGURE.QuotientsSymmetry
