import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentData

/-! # Descent of comparisons between evaluated records in Theorem 10.8

## Implementation notes

Lift both components of a comparison in the two-fiber product of
Construction 8.8. Retaining the second arrow allows the value groupoid
to have nontrivial automorphisms. Naturality of the evaluation and
inclusion squares reduces compatibility of the lifts to the local
pullback equation, so only faithfulness is needed on ambient values.
-/

noncomputable section
namespace SHIGURE.EvaluatedDescent
open CategoryTheory CategoryTheory.Limits ConstrainedChanges Reconstruction
universe u v w t i j k l m n p q
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {V : Type m} [Category.{n} V] {W : Type p} [Category.{q} W]
  {F : C ⥤ M} {G : D ⥤ N} {I : V ⥤ M} {J : W ⥤ N}
  {R : C ⥤ D} {S : M ⥤ N} {T : V ⥤ W}
  (e : R ⋙ G ≅ F ⋙ S) (d : T ⋙ J ≅ I ⋙ S)

/-- Uniqueness of comparisons for `restrict` in Theorem 10.8 follows from
uniqueness on marked records and allowed values in Definition 10.7. -/
theorem faithful [R.Faithful] [T.Faithful] : (restrict e d).Faithful where
  map_injective := by
    intro X Y f g h
    apply CategoricalPullback.hom_ext
    · apply R.map_injective
      exact congrArg (fun p : (restrict e d).obj X ⟶ (restrict e d).obj Y => p.fst) h
    · apply T.map_injective
      exact congrArg (fun p : (restrict e d).obj X ⟶ (restrict e d).obj Y => p.snd) h

/-- Existence of comparisons for `restrict` in Theorem 10.8 uses descent
of both component arrows and local detection of equality in the ambient
value category as in Definition 10.7. -/
theorem full [R.Full] [T.Full] [S.Faithful] : (restrict e d).Full where
  map_surjective := by
    intro X Y f
    obtain ⟨g, hg⟩ := R.map_surjective (X := X.fst) (Y := Y.fst) f.fst
    obtain ⟨k, hk⟩ := T.map_surjective (X := X.snd) (Y := Y.snd) f.snd
    have comm : F.map g ≫ Y.iso.hom = X.iso.hom ≫ I.map k := by
      have he := e.hom.naturality g
      have hd := d.inv.naturality k
      dsimp only [Functor.comp_map] at he hd
      apply S.map_injective
      apply (cancel_mono (d.inv.app Y.snd)).mp
      apply (cancel_epi (e.hom.app X.fst)).mp
      simp only [S.map_comp, Category.assoc]
      rw [← reassoc_of% he, hg, hd, hk, ← Category.assoc (S.map X.iso.hom),
        ← Category.assoc (e.hom.app X.fst)]
      exact f.w
    exact ⟨⟨g, k, comm⟩, CategoricalPullback.hom_ext hg hk⟩

end SHIGURE.EvaluatedDescent
