import Mathlib.CategoryTheory.NatTrans

/-! # Pasting the original and refixed compositor squares -/

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

/-- The pasting that combines the initial two coefficient maps first.
Pasting lemma for transportFiberPasting in Theorem 7.7. The input squares
come from the inclusion of the fixed fiber in the total category. -/
theorem transportTower_leftPasting {C E : Type*} [Category* C] [Category* E]
    (H : C ⥤ E) {a b c d : C} {b' c' d' e' : E}
    (r : a ⟶ b) (t : b ⟶ c) (n : a ⟶ d) (s : d ⟶ c)
    (r' : H.obj b ⟶ b') (s' : H.obj c ⟶ c') (t' : b' ⟶ c')
    (u : c' ⟶ e') (n' : H.obj d ⟶ d') (v : d' ⟶ e')
    (first : r ≫ t = n ≫ s) (natural : H.map t ≫ s' = r' ≫ t')
    (second : (H.map s ≫ s') ≫ u = n' ≫ v) :
    (H.map r ≫ r') ≫ t' ≫ u = H.map n ≫ n' ≫ v := by
  calc
    _ = (H.map r ≫ H.map t) ≫ s' ≫ u := by
      simpa only [Category.assoc] using congrArg (fun k => H.map r ≫ k ≫ u) natural.symm
    _ = H.map n ≫ ((H.map s ≫ s') ≫ u) := by
      rw [← Functor.map_comp, first, Functor.map_comp]
      simp only [Category.assoc]
    _ = _ := congrArg (fun k => H.map n ≫ k) second

/-- Read the composed refix in the native category and expose the final two stages together.
Pasting lemma for transportFiberPasting in Theorem 7.7. The input squares
come from the inclusion of the fixed fiber in the total category. -/
theorem transportTower_rightStart {C E : Type*} [Category* C] [Category* E]
    (H : C ⥤ E) {a b c : C} {d e k : E}
    (r : a ⟶ b) (s : b ⟶ c) (t : H.obj c ⟶ d) (u : d ⟶ e) (v : e ⟶ k)
    (i : a ⟶ c) (readout : i = r ≫ s) :
    (H.map i ≫ t) ≫ u ≫ v = H.map r ≫ ((H.map s ≫ t) ≫ u) ≫ v := by
  rw [readout]
  simp only [Functor.map_comp, Category.assoc]

/-- Naturality moves the first refix past the original compositor of the final two stages.
Pasting lemma for transportFiberPasting in Theorem 7.7. The input squares
come from the inclusion of the fixed fiber in the total category. -/
theorem transportTower_rightNativeMiddle {A C E : Type*}
    [Category* A] [Category* C] [Category* E]
    (G : A ⥤ C) (H : C ⥤ E) (K : A ⥤ E) (n : NatTrans (G ⋙ H) K)
    {a b : A} {d e : E} (r : a ⟶ b) (q : K.obj b ⟶ d) (v : d ⟶ e) :
    H.map (G.map r) ≫ (n.app b ≫ q) ≫ v = n.app a ≫ ((K.map r ≫ q) ≫ v) := by
  calc
    _ = ((G ⋙ H).map r ≫ n.app b) ≫ q ≫ v := by simp only [Category.assoc, Functor.comp_map]
    _ = _ := by
      rw [n.naturality r]
      simp only [Category.assoc]

end SHIGURE.SemanticChanges.NativeFixedReduct
