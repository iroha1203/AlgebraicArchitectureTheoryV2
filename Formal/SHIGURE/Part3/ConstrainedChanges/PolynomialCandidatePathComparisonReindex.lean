import Mathlib.CategoryTheory.PathCategory.Basic

/-! # Restrict an existing whole path comparison along a map of generators -/

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

variable {V W C : Type*} [Quiver V] [Quiver W] [Category* C]
    (ρ : V ⥤q W) (F G : W ⥤q C)

/-- Evaluate a restricted diagram on the image path to reuse naturality under Definition 8.5
generator reindexing. -/
private theorem map_reindexedPath {a b : V} (p : Quiver.Path a b) :
    (Paths.lift (ρ ⋙q F)).map p = (Paths.lift F).map (ρ.mapPath p) := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    simp only [Paths.lift_cons, Prefunctor.mapPath_cons, ih]
    rfl

/-- Restrict the same original whole path comparison, evaluating its
naturality on the actual image path under the given generator map. -/
noncomputable def reindexPathIso (e : Paths.lift F ≅ Paths.lift G) :
    Paths.lift (ρ ⋙q F) ≅ Paths.lift (ρ ⋙q G) :=
  NatIso.ofComponents (fun z => e.app (ρ.obj z)) (by
    intro z w p
    rw [map_reindexedPath, map_reindexedPath]
    exact e.hom.naturality (ρ.mapPath p))

/-- Restriction keeps a comparison component at the actual image vertex. -/
theorem reindexPathIso_app (e : Paths.lift F ≅ Paths.lift G) (z : V) :
    (reindexPathIso ρ F G e).app z = e.app (ρ.obj z) := rfl

end SHIGURE.ConstrainedChanges
