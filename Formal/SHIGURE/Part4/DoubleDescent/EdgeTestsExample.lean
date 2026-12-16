import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsIdentity
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareOverlap
import Mathlib.CategoryTheory.Products.Basic

/-! # Testing a diagonal and a three-step family of charts on two labels

On the common restriction of Example 10.5 the charts all use the same
sheaf. Keep the diagonal label and the label on each off-diagonal
edge separate. On a triple of distinct indices the latter label
occurs twice on the left and once on the right.
-/

noncomputable section
namespace SHIGURE.Transition.Tests.Example
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example
variable (S : Scheme.{0})

/-- Both ordered edge types have the same sheaf at each end. -/
def both : ZariskiSheaf S ⥤ ZariskiSheaf S × ZariskiSheaf S :=
  (𝟭 _).prod' (𝟭 _)

/-- Read the diagonal from the first factor, all three other edges from the second. -/
def probes : Tests (both S) (both S) (ZariskiSheaf S) (ZariskiSheaf S) :=
  let e : Edge (both S) (both S) (𝟭 _) (𝟭 _) :=
    ⟨CategoryTheory.Prod.snd _ _, ⟨Iso.refl _, Iso.refl _⟩⟩
  ⟨𝟭 _, ⟨CategoryTheory.Prod.fst _ _, ⟨Iso.refl _, Iso.refl _⟩⟩, 𝟭 _, 𝟭 _, 𝟭 _, e, e, e⟩

/-- The two choices of label are independent. -/
def datum (d e : two S ≅ two S) : Data (both S) (both S) := ⟨two S, d.prod e⟩

/-- The unit and triple equations see the two different components. -/
theorem valid_iff (d e : two S ≅ two S) :
    (probes S).valid (datum S d e) ↔ d.hom = 𝟙 _ ∧ e.hom ≫ e.hom = e.hom := by
  change (𝟙 _ ≫ d.hom ≫ 𝟙 _ = 𝟙 _ ∧
    (𝟙 _ ≫ e.hom ≫ 𝟙 _) ≫ (𝟙 _ ≫ e.hom ≫ 𝟙 _) = (𝟙 _ ≫ e.hom ≫ 𝟙 _)) ↔ _
  simp

/-- Each equation can fail while the other holds. -/
theorem contrast (x : S) :
    (probes S).valid (datum S (Iso.refl _) (Iso.refl _)) ∧
    ¬ (probes S).valid (datum S (swap S) (Iso.refl _)) ∧
    ¬ (probes S).valid (datum S (Iso.refl _) (swap S)) := by
  rw [valid_iff, valid_iff, valid_iff]
  refine ⟨⟨rfl, Category.id_comp _⟩, fun h => swap_ne S x h.1, fun h => swap_ne S x ?_⟩
  exact (cancel_epi (swap S).hom).mp (h.2.trans (Category.comp_id _).symm)

/-- Reading the diagonal from the other component changes the test. -/
def changed : Tests (both S) (both S) (ZariskiSheaf S) (ZariskiSheaf S) :=
  { probes S with diag := (probes S).first }

/-- No compatible comparison can replace the diagonal by a different
edge. This holds even with the vertex comparison left free. -/
theorem no_exchange (x : S) (i : 𝟭 _ ⋙ (changed S).vertex ≅ (probes S).vertex ⋙ 𝟭 _) :
    ¬ Nonempty (Edge.Exchange (Change.identity (both S) (both S))
      (probes S).diag (changed S).diag (R := 𝟭 _) i i) := by
  rintro ⟨W⟩
  let X := datum S (Iso.refl _) (swap S)
  have h := (Tests.unit_iff (𝟭 _) (i.app X.obj) _ _ (W.square X)).mp (contrast S x).1.1
  change 𝟙 _ ≫ (𝟙 _ ≫ (swap S).hom ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ at h
  exact swap_ne S x (by simpa using h)

/-- In particular the full unit and triple comparisons cannot exist. -/
theorem no_changed_tests (x : S) :
    ¬ Nonempty (Tests.Exchange (Change.identity (both S) (both S))
      (probes S) (changed S) (𝟭 _) (𝟭 _)) :=
  fun ⟨W⟩ => no_exchange S x W.vertex ⟨W.diag⟩

end SHIGURE.Transition.Tests.Example
