import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Evaluation
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Lifts

/-! # Why local detection of the allowed values is needed

## Implementation notes

Test the descent criterion on the actual action of enlarging the compatible
subgroup. All restriction functors on raw records, models and values are
identities, hence equivalences. The solution category detects failure of
reflection already for the identity homomorphism and the full visible group.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.Lifts

open CategoryTheory

variable {G Q : Type*} [Group G] [Group Q] (r : G →* Q)
  {Γ Γ' : Subgroup G} (h : Γ ≤ Γ') {Δ : Subgroup Q} (δ : Δ)

/-- Enlarge the allowed values while retaining every marked record. -/
def enlarge : Restriction (evaluation r Γ Δ) (evaluation r Γ' Δ)
    (Discrete.mk δ) (Discrete.mk δ) where
  records := 𝟭 _
  models := 𝟭 _
  endpoint := (endpoint r).leftUnitor ≪≫ (endpoint r).rightUnitor.symm
  mark := Iso.refl _
  values := id
  allowed _ hx := h hx
  read _ _ := rfl

/-- The value restriction is local exactly if membership is also reflected. -/
theorem enlarge_local : (enlarge r h δ).LocalValues ↔ Γ = Γ' := by
  rw [(enlarge r h δ).localValues_iff]
  change Function.Bijective (@id G) ∧ (∀ x : G, x ∈ Γ ↔ x ∈ Γ') ↔ Γ = Γ'
  exact ⟨fun H => SetLike.ext H.2, fun H => ⟨Function.bijective_id, fun _ => H ▸ Iff.rfl⟩⟩

/-- A strict enlargement can create a local solution with no global source.
This forbids an equivalence even though raw records and their comparisons
are unchanged and the forward membership implication holds. -/
theorem failure {g : G} (hg : g ∈ Γ') (h₀ : g ∉ Γ) :
    let x : (⊤ : Subgroup G) := ⟨g, trivial⟩
    ¬ (enlarge (MonoidHom.id G) h x).solutions.IsEquivalence := by
  intro x H
  have hy : Nonempty (Solution (MonoidHom.id G) Γ' x) := by
    rw [nonempty_iff, Subgroup.map_id]
    exact hg
  have hz : Nonempty (Solution (MonoidHom.id G) Γ x) :=
    hy.map (enlarge (MonoidHom.id G) h x).solutions.asEquivalence.inverse.obj
  rw [nonempty_iff, Subgroup.map_id] at hz
  exact h₀ hz

/-- Conversely, with reflection the very same construction is effective. -/
theorem effective_enlarge (e : Γ = Γ') : (enlarge r h δ).solutions.IsEquivalence := by
  letI : (enlarge r h δ).records.IsEquivalence :=
    inferInstanceAs (𝟭 (Discrete G)).IsEquivalence
  letI : (enlarge r h δ).models.Full := inferInstanceAs (𝟭 (Discrete Q)).Full
  letI : (enlarge r h δ).models.Faithful := inferInstanceAs (𝟭 (Discrete Q)).Faithful
  exact (enlarge r h δ).effective ((enlarge_local r h δ).mpr e)

/-- The visible change 1 modulo 2, with and without reflection of the
allowed-value test. The model, raw records and evaluation map agree. -/
theorem enlarge_localValues_pair :
    let x : (⊤ : Subgroup (Multiplicative (ZMod 2))) := ⟨Multiplicative.ofAdd 1, trivial⟩
    (enlarge (MonoidHom.id _) (le_refl (⊥ : Subgroup (Multiplicative (ZMod 2)))) x).LocalValues ∧
      ¬ (enlarge (MonoidHom.id _)
        (show (⊥ : Subgroup (Multiplicative (ZMod 2))) ≤ ⊤ from bot_le) x).LocalValues := by
  intro x
  exact ⟨(enlarge_local _ _ _).mpr rfl, fun h => bot_ne_top ((enlarge_local _ _ _).mp h)⟩

end SHIGURE.SolutionFamily.Lifts
