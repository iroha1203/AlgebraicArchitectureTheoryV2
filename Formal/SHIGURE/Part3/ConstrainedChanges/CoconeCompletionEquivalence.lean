import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletion

/-! # Cocones recover every completion of the terminal extension

The inverse uses the complete fixed identification, without requiring any
of the ordinary diagram arrows or cocone legs to be invertible.

## Implementation notes

The terminal-extension shape is mathlib `WithTerminal`. We recover a cocone
from its actual new apex and arrows, and use `liftUnique` for the comparison;
replacing the ordinary arrows by a groupoid would lose the cocone data.
-/

universe u v u₁ v₁
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
variable {K : Type u} [Category.{v} K] {A : Type u₁} [Category.{v₁} A]

/-- The actual cocone underlying a possibly non-strict completion. -/
def completionCocone (d : K ⥤ A)
    (D : DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d) : Cocone d where
  pt := D.fst.of.obj .star
  ι.app k := (fixedIdentification _ d D).inv.app k ≫ D.fst.of.map (WithTerminal.homFrom k)
  ι.naturality k l f := by
    dsimp
    rw [Category.comp_id, ← Category.assoc,
      (fixedIdentification _ d D).inv.naturality f, Category.assoc, Functor.comp_map,
      ← D.fst.of.map_comp]
    rfl

/-- Equation (8.2), expressed using the inverse fixed identifications. -/
theorem completion_comparison_inverse (d : K ⥤ A)
    {D E : DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d}
    (β : D ⟶ E) (k : K) :
    (fixedIdentification _ d D).inv.app k ≫ β.fst.iso.hom.app (.of k) =
      (fixedIdentification _ d E).inv.app k := by
  have h := congrArg (fun e => e.inv.app k) (diagramCompletion_comparison _ d β)
  dsimp at h
  rw [← h, Category.assoc]
  simp [WithTerminal.incl]

/-- All completion comparisons act on the recovered apex and cocone legs. -/
def completionCoconeMap (d : K ⥤ A)
    {D E : DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d}
    (β : D ⟶ E) : completionCocone d D ⟶ completionCocone d E where
  hom := β.fst.iso.hom.app .star
  w k := by
    dsimp [completionCocone]
    rw [Category.assoc, β.fst.iso.hom.naturality, ← Category.assoc]
    change ((fixedIdentification _ d D).inv.app k ≫ β.fst.iso.hom.app (.of k)) ≫ _ = _
    rw [completion_comparison_inverse]

/-- Recover the independent category of cocones from non-strict completions. -/
def completionToCocone (d : K ⥤ A) :
    DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d ⥤ Cocone d where
  obj := completionCocone d
  map := completionCoconeMap d
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Extend an apex isomorphism by identities on every fixed vertex. -/
def coconeCompletionIso (d : K ⥤ A) {c e : Cocone d} (β : c ≅ e) :
    coconeCompletionDiagram d c ≅ coconeCompletionDiagram d e :=
  NatIso.ofComponents (fun x => match x with
    | .of _ => Iso.refl _
    | .star => { hom := β.hom.hom, inv := β.inv.hom }) (by
      rintro (k | k) (l | l) f
      · simp [coconeCompletionDiagram, WithTerminal.lift]
      · simp [coconeCompletionDiagram, WithTerminal.lift]
      · exact f.elim
      · simp [coconeCompletionDiagram, WithTerminal.lift])

/-- The full comparison functor; only comparisons, rather than legs, are invertible. -/
def coconeToCompletion (d : K ⥤ A) :
    Core (Cocone d) ⥤ DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d where
  obj c := coconeCompletion d c.of
  map β := endpointFiberHom _ _ (CoreHom.mk (coconeCompletionIso d β.iso)) (by
    apply Core.hom_ext
    ext k
    simp [diagramRestriction, coconeCompletion, diagramCompletionObj, coconeCompletionIso,
      WithTerminal.incl, coconeCompletionDiagram])
  map_id _ := by
    apply CategoricalPullback.hom_ext
    · apply Core.hom_ext
      ext x
      cases x <;> rfl
    · apply Subsingleton.elim
  map_comp _ _ := by
    apply CategoricalPullback.hom_ext
    · apply Core.hom_ext
      ext x
      cases x with
      | of k =>
        change 𝟙 (d.obj k) = 𝟙 (d.obj k) ≫ 𝟙 (d.obj k)
        exact (CategoryTheory.Category.id_comp _).symm
      | star => rfl
    · apply Subsingleton.elim

/-- Restoring a completion produces a whole-diagram isomorphism whose fixed
components are exactly its original specified identification. -/
def completionCoconeIso (d : K ⥤ A)
    (D : DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d) :
    D.fst.of ≅ coconeCompletionDiagram d (completionCocone d D) :=
  WithTerminal.liftUnique d _ _ D.fst.of (fixedIdentification _ d D) (Iso.refl _) (by
    intro k
    dsimp [completionCocone]
    simp)

/-- The restored isomorphism satisfies (8.2), including every fixed component. -/
def completionCoconeComparison (d : K ⥤ A)
    (D : DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d) :
    D ⟶ coconeCompletion d (completionCocone d D) :=
  endpointFiberHom _ _ (CoreHom.mk (completionCoconeIso d D)) (by
    apply Core.hom_ext
    ext k
    change (fixedIdentification _ d D).hom.app k ≫ 𝟙 (d.obj k) =
      (fixedIdentification _ d D).hom.app k
    exact CategoryTheory.Category.comp_id _)

/-- Compute categorical inverses in the core after projecting a fiber comparison. -/
private theorem core_inv_iso {C : Type*} [Category* C] {x y : Core C} (β : x ⟶ y) :
    (CategoryTheory.inv β).iso = β.iso.symm := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- Every object and every comparison of the non-strict completion groupoid
is recovered by the core of the ordinary mathlib cocone category. -/
def coconeCompletionEquivalence (d : K ⥤ A) :
    Core (Cocone d) ≌ DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d :=
  CategoryTheory.Equivalence.mk (coconeToCompletion d)
    (Core.functorToCore (completionToCocone d))
    (NatIso.ofComponents (fun c => Core.isoMk (Cocones.ext (Iso.refl _) (by
      intro k
      simp [completionToCocone, coconeToCompletion, completionCocone, coconeCompletion,
        diagramCompletionObj, fixedIdentification, coconeCompletionDiagram,
        WithTerminal.incl]))) (by
      intro c e β
      apply Core.hom_ext
      ext
      simp [completionToCocone, completionCoconeMap, coconeToCompletion, coconeCompletionIso]))
    (NatIso.ofComponents (fun D => (asIso (completionCoconeComparison d D)).symm) (by
      intro D E β
      apply CategoricalPullback.hom_ext
      · apply Core.hom_ext
        ext x
        cases x with
        | of k =>
          simp [completionToCocone, completionCoconeMap, coconeToCompletion,
            coconeCompletionIso, completionCoconeComparison, completionCoconeIso,
            WithTerminal.liftUnique, core_inv_iso, coconeCompletionDiagram]
          change 𝟙 (d.obj k) ≫ (fixedIdentification _ d E).inv.app k =
            (fixedIdentification _ d D).inv.app k ≫ β.fst.iso.hom.app (.of k)
          rw [CategoryTheory.Category.id_comp]
          exact (completion_comparison_inverse d β k).symm
        | star =>
          simp [completionToCocone, completionCoconeMap, coconeToCompletion,
            coconeCompletionIso, completionCoconeComparison, completionCoconeIso,
            WithTerminal.liftUnique, core_inv_iso]
          change β.fst.iso.hom.app .star ≫ 𝟙 _ = 𝟙 _ ≫ β.fst.iso.hom.app .star
          rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      · apply Subsingleton.elim))

end SHIGURE.ConstrainedChanges
