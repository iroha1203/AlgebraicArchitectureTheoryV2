import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSpecifiedInverse

/-! # Keeping specified comparison graphs on the overlap

## Implementation notes

Use the chosen inverses on the outside categories. Between these two
assembled objects, Theorem 22.2 gives the unique isomorphism reading
to the supplied graph, conjugated by the prescribed changes of names.
The endpoint comparisons of the recovery square are precisely the two
counits. They also determine the inverse maps on both projections.
-/

noncomputable section

universe u v u' v' w z w' z' r s r' s'

namespace SHIGURE.Reconstruction.Relative.Gluing

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {M : Type w} [Category.{z} M] {M' : Type w'} [Category.{z'} M']
  {D : Type r} [Category.{s} D] {D' : Type r'} [Category.{s'} D']
  {F : C ⥤ M} {G : D ⥤ M} {F' : C' ⥤ M'} {G' : D' ⥤ M'}
  (L : C ≌ C') (B : M ⥤ M') [B.Full] [B.Faithful] (R : D ≌ D')
  (e : L.functor ⋙ F' ≅ F ⋙ B) (d : R.functor ⋙ G' ≅ G ⋙ B)

local notation "K" => pullbackMap L.functor B R.functor e d

/-- Assemble the two tables first and recover the specified identification
between exactly those objects. -/
def decode (x : CategoricalPullback F' G') : CategoricalPullback F G :=
  ⟨L.inverse.obj x.fst, R.inverse.obj x.snd, Pullback.glue L.functor B R.functor e d x
    (L.counitIso.app x.fst) (R.counitIso.app x.snd)⟩

/-- Recovery above the two given counits, without a free choice of an
automorphism at either endpoint. -/
def recovered (x : CategoricalPullback F' G') : (K).obj (decode L B R e d x) ≅ x :=
  Pullback.restore L.functor B R.functor e d x (L.counitIso.app x.fst) (R.counitIso.app x.snd)

/-- Recover the actual primitive data, including all fixed identifications. -/
def equivalence : CategoricalPullback F G ≌ CategoricalPullback F' G' :=
  Specified.equivalence (Pullback.fullyFaithful L.functor B R.functor e d)
    (decode L B R e d) (recovered L B R e d)

local notation "E" => equivalence L B R e d

/-- The two components of the counit are specified by the outside presentations. -/
theorem counit (x : CategoricalPullback F' G') :
    ((E).counitIso.hom.app x).fst = L.counitIso.hom.app x.fst ∧
      ((E).counitIso.hom.app x).snd = R.counitIso.hom.app x.snd := ⟨rfl, rfl⟩

/-- The inverse restores each actual component of a local comparison. -/
theorem inverse_map {x y : CategoricalPullback F' G'} (f : x ⟶ y) :
    ((E).inverse.map f).fst = L.inverse.map f.fst ∧
      ((E).inverse.map f).snd = R.inverse.map f.snd := by
  have h := (E).counitIso.hom.naturality f
  constructor
  · apply L.functor.map_injective
    apply (cancel_mono (L.counitIso.hom.app y.fst)).mp
    exact (congrArg (fun c => c.fst) h).trans (L.counitIso.hom.naturality f.fst).symm
  · apply R.functor.map_injective
    apply (cancel_mono (R.counitIso.hom.app y.snd)).mp
    exact (congrArg (fun c => c.snd) h).trans (R.counitIso.hom.naturality f.snd).symm

/-- The unit is the supplied change of names on each leg. -/
theorem unit (x : CategoricalPullback F G) :
    ((E).unitIso.hom.app x).fst = L.unitIso.hom.app x.fst ∧
      ((E).unitIso.hom.app x).snd = R.unitIso.hom.app x.snd := by
  have h := (E).functor_unitIso_comp x
  constructor
  · apply L.functor.map_injective
    apply (cancel_mono (L.counitIso.hom.app (L.functor.obj x.fst))).mp
    exact (congrArg (fun c => c.fst) h).trans (L.functor_unitIso_comp x.fst).symm
  · apply R.functor.map_injective
    apply (cancel_mono (R.counitIso.hom.app (R.functor.obj x.snd))).mp
    exact (congrArg (fun c => c.snd) h).trans (R.functor_unitIso_comp x.snd).symm

end SHIGURE.Reconstruction.Relative.Gluing
