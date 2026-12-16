import Formal.SHIGURE.Part4.Ariadne.RigidEdge
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Mathlib.CategoryTheory.SingleObj

/-! # A projected value alone does not specify admissible arrows in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.MonoidExample
open CategoryTheory

/-- Forget the multiplicative natural-number label. -/
def forget : SingleObj ℕ ⥤ SingleObj ℕ := (Functor.const _).obj (SingleObj.star ℕ)

/-- The two loops start with identity operations, with trivial core and lifts. -/
def selection : Selection forget (𝟭 _) (fun _ : Quiver.SingleObj Bool => SingleObj.star ℕ) where
  original _ := 𝟙 (SingleObj.star ℕ)
  strong _ := Strong.iso _ (Iso.refl (SingleObj.star ℕ))
  projected _ := Strong.iso _ (Iso.refl (SingleObj.star ℕ))
  core _ := 1
  lift _ := 1
  over _ := map_one _
  comm _ := ⟨⟨fun a b => arrow_injective (Nat.mul_comm (arrow a) (arrow b))⟩⟩

variable (e : Edge (Quiver.SingleObj Bool))

/-- The reference arrow itself passes both tests. -/
theorem allowed : selection.Admissible e (selection.base e) :=
  ⟨selection.base_strong e, rfl⟩

/-- Zero has the same image but cannot be a strong edge because
the identity cannot factor through it. -/
theorem excluded : forget.map (0 : ℕ) = forget.map (selection.base e) ∧
    ¬ selection.Admissible e (0 : ℕ) := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨a, ⟨_, ha⟩, _⟩ := Strong.factor h.1 (𝟙 _) (𝟙 _) (Category.comp_id _).symm
  exact Nat.zero_ne_one ((Nat.mul_zero a).symm.trans ha)

/-- In particular no lift in the fibre can represent this endomorphism. -/
theorem no_lift : ¬ ∃ c : Vertical (forget ⋙ 𝟭 _) (SingleObj.star ℕ),
    projection forget (𝟭 _) _ c = selection.core e ∧
      (0 : ℕ) = selection.original e ≫ arrow c := by
  rintro ⟨c, hc, h⟩
  exact (excluded e).2 (selection.admissible_of_lift e _ c hc h)

end SHIGURE.Ariadne.MonoidExample
