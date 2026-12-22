import Formal.SHIGURE.Part7.LocalReconstruction.RelativeReconstruction

/-! # Exact transport of the two marked pullbacks in Construction 20.5

## Implementation notes

The comparison with a local push can be an equality only when the
comparison on records has no residual automorphism. The other legs of
both pullbacks are discrete. Their commuting squares then identify the
marks themselves, even when the endpoint model has automorphisms.
-/

noncomputable section

universe b h v u w m k i j l n

namespace SHIGURE.Reconstruction.Relative.Presentation

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

/-- With a discrete second leg the first equality arrow forces equality
of the whole triple and of the comparison carrying its mark. -/
private theorem discrete_pullback {C D : Type*} [Category* C] [Category* D]
    {I : Type*} {F : C ⥤ D} {G : Discrete I ⥤ D} {x y : CategoricalPullback F G}
    (f : x ⟶ y) (hf : ∃ e : x.fst = y.fst, f.fst = eqToHom e) :
    ∃ h : x = y, f = eqToHom h := by
  obtain ⟨a, i, α⟩ := x
  obtain ⟨b, j, β⟩ := y
  obtain ⟨he, ha⟩ := hf
  change a = b at he
  subst b
  obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom f.snd)
  have hi : f.snd = 𝟙 i := Subsingleton.elim _ _
  have h := f.w
  rw [ha, hi, eqToHom_refl, F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h
  obtain rfl : β = α := Iso.ext h
  exact ⟨rfl, CategoricalPullback.hom_ext ha hi⟩

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  (A : Evaluation.{b,h,v,u,w,m,k} R)

/-- If the comparison of record transports is an equality arrow at the
selected record, reading commutes with push on the entire marked solution. -/
theorem total_push_eq (x : A.Total) {a : U} (τ : x.base ⟶ a)
    (h : ∃ e : (P.record a).functor.obj
          ((R.changes.map τ.toLoc).toFunctor.obj x.fiber.fst.fst) =
        (P.localRecords.changes.map τ.toLoc).toFunctor.obj
          ((P.record x.base).functor.obj x.fiber.fst.fst),
      (P.recordReading.naturality τ).hom.app x.fiber.fst.fst = eqToHom e) :
    (P.total A).obj (push x τ) = push ((P.total A).obj x) τ := by
  let f := P.move A τ x.fiber
  obtain ⟨e, _⟩ := discrete_pullback f (discrete_pullback f.fst h)
  exact congrArg (fun y => (⟨a, y⟩ : (P.evaluation A).Total)) e

end SHIGURE.Reconstruction.Relative.Presentation
