import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentData

/-! # Descent of all endpoint comparisons in Theorem 10.8

## Implementation notes

Lift the underlying arrow using fullness on records. Naturality of the
endpoint square and cancellation of the two comparison isomorphisms then
reduce the fixed-mark equation to an equality detected on endpoints.
This separates the two uses of faithfulness and avoids choosing an inverse
functor on records.
-/

noncomputable section
namespace SHIGURE.MarkedDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {F : C ⥤ M} {G : D ⥤ N} {R : C ⥤ D} {S : M ⥤ N}
  (e : R ⋙ G ≅ F ⋙ S) {a : M} {b : N} (δ : S.obj a ≅ b)

/-- Uniqueness of comparisons for `restrict` in Theorem 10.8 follows from
uniqueness on records, since the fixed leg of Construction 8.8 is discrete. -/
theorem faithful [R.Faithful] : (restrict e δ).Faithful where
  map_injective := by
    intro X Y f g h
    apply Limits.CategoricalPullback.hom_ext
    · apply R.map_injective
      exact congrArg (fun p : (restrict e δ).obj X ⟶ (restrict e δ).obj Y => p.fst) h
    · exact Subsingleton.elim _ _

/-- Existence of comparisons for `restrict` in Theorem 10.8 uses descent of
record arrows and local detection of the fixed-trivialization equation. -/
theorem full [R.Full] [S.Faithful] : (restrict e δ).Full where
  map_surjective := by
    intro X Y f
    obtain ⟨g, hg⟩ := R.map_surjective (X := X.fst) (Y := Y.fst) f.fst
    have comm : F.map g ≫ Y.iso.hom = X.iso.hom := by
      have hn := e.hom.naturality g
      dsimp only [Functor.comp_map] at hn
      apply S.map_injective
      apply (cancel_mono δ.hom).mp
      apply (cancel_epi (e.hom.app X.fst)).mp
      rw [S.map_comp, Category.assoc, ← reassoc_of% hn, hg]
      exact endpointFiber_hom_condition G b f
    exact ⟨endpointFiberHom F a g comm,
      Limits.CategoricalPullback.hom_ext hg (Subsingleton.elim _ _)⟩

end SHIGURE.MarkedDescent
