import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathComparisons

/-! # Comparing the original and reconstructed timed path groupoids (Theorem E.6)

## Implementation notes

Use the two fully faithful readings of states and witnessed changes, with their
natural comparison over semantic changes as in Theorems 22.2 and 22.5. On the
actual §8.4 path functor each comparison has a unique preimage. The proof
cancels the specified endpoint isomorphisms and the naturality squares of the
reading. It uses no assumption of surjectivity on all objects. This matters
when comparing only the specified finite carriers.
-/

namespace SHIGURE.TimedPaths.Transport

noncomputable section

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges

universe c ch e eh d dh v vh j

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]
    {D : Type d} [Category.{dh} D] {V : Type v} [Groupoid.{vh} V]
    (F : E ⥤ ChangeGroupoid C) (H : V ⥤ ChangeGroupoid D)
    (B : C ⥤ D) (L : E ⥤ V) (η : L ⋙ H ≅ F ⋙ mapChanges B)
    {J : Type j} {n : ℕ} (pos : J → Fin (n + 1)) (a : J → C) (b : J → D)
    (δ : ∀ k, B.obj (a k) ≅ b k)

/-- The actual §8.4 map, retaining the particular fixed comparisons at every time. -/
abbrev pathMap := generalFixedPathMap F H B L η n pos a b δ

variable (hb : B.FullyFaithful) (hl : L.FullyFaithful)
    (x y : GeneralFixedPath F n pos a)
    (f : (pathMap F H B L η pos a b δ).obj x ⟶ (pathMap F H B L η pos a b δ).obj y)

/-- Recover each original state comparison and each original witnessed rule comparison. -/
def components : ComparisonRows x y :=
  (fun i => ⟨hb.preimageIso (f.fst.vertex i).iso⟩, fun i => hl.preimage (f.fst.edge i))

/-- The recovered vertex action realizes precisely the desired state map. -/
theorem vertex (i : Fin (n + 1)) :
    B.map ((components F H B L η pos a b δ hb hl x y f).1 i).iso.hom =
      (f.fst.vertex i).iso.hom := hb.map_preimage _

/-- The recovered edge is the original rule comparison with its full witness. -/
theorem edge (i : Fin n) :
    L.map ((components F H B L η pos a b δ hb hl x y f).2 i) = f.fst.edge i :=
  hl.map_preimage _

/-- Naturality of the inverse comparison reflects the source square. -/
theorem source_square (i : Fin n) :
    let u := components F H B L η pos a b δ hb hl x y f
    (u.1 i.castSucc).iso.hom ≫ (y.fst.sourceIso i).hom =
      (x.fst.sourceIso i).hom ≫ (F.map (u.2 i)).iso.hom.left := by
  let u := components F H B L η pos a b δ hb hl x y f
  let s (z : E) := (Arrow.leftFunc : Arrow D ⥤ D).mapIso ((η.app z).inv.iso)
  have w : B.map (F.map (u.2 i)).iso.hom.left ≫ (s (y.fst.edge i)).hom =
      (s (x.fst.edge i)).hom ≫ (H.map (L.map (u.2 i))).iso.hom.left :=
    congrArg (fun g : (F ⋙ mapChanges B).obj (x.fst.edge i) ⟶ (L ⋙ H).obj (y.fst.edge i) =>
      g.iso.hom.left) (η.inv.naturality (u.2 i))
  have hv : B.map (u.1 i.castSucc).iso.hom = (f.fst.vertex i.castSucc).iso.hom :=
    vertex F H B L η pos a b δ hb hl x y f _
  have he : L.map (u.2 i) = f.fst.edge i := edge F H B L η pos a b δ hb hl x y f _
  apply hb.map_injective
  apply (cancel_mono (s (y.fst.edge i)).hom).mp
  rw [B.map_comp, B.map_comp, Category.assoc, Category.assoc, w, hv, he,
    ← Category.assoc (B.map (x.fst.sourceIso i).hom)]
  exact f.fst.source_comm i

/-- Naturality of the forward comparison reflects the target square. -/
theorem target_square (i : Fin n) :
    let u := components F H B L η pos a b δ hb hl x y f
    (F.map (u.2 i)).iso.hom.right ≫ (y.fst.targetIso i).hom =
      (x.fst.targetIso i).hom ≫ (u.1 i.succ).iso.hom := by
  let u := components F H B L η pos a b δ hb hl x y f
  let t (z : E) := (Arrow.rightFunc : Arrow D ⥤ D).mapIso ((η.app z).hom.iso)
  have w : (H.map (L.map (u.2 i))).iso.hom.right ≫ (t (y.fst.edge i)).hom =
      (t (x.fst.edge i)).hom ≫ B.map (F.map (u.2 i)).iso.hom.right :=
    congrArg (fun g : (L ⋙ H).obj (x.fst.edge i) ⟶ (F ⋙ mapChanges B).obj (y.fst.edge i) =>
      g.iso.hom.right) (η.hom.naturality (u.2 i))
  have hv : B.map (u.1 i.succ).iso.hom = (f.fst.vertex i.succ).iso.hom :=
    vertex F H B L η pos a b δ hb hl x y f _
  have he : L.map (u.2 i) = f.fst.edge i := edge F H B L η pos a b δ hb hl x y f _
  apply hb.map_injective
  apply (cancel_epi (t (x.fst.edge i)).hom).mp
  rw [B.map_comp, B.map_comp, ← Category.assoc, ← w, he, hv,
    Category.assoc, ← Category.assoc (t (x.fst.edge i)).hom]
  exact f.fst.target_comm i

/-- Even repeated fixed positions are checked against their individual identifications. -/
theorem pin_square (k : J) :
    let u := components F H B L η pos a b δ hb hl x y f
    (u.1 (pos k)).iso.hom ≫ (generalFixedIdentification y k).hom =
      (generalFixedIdentification x k).hom := by
  have h := generalFixedPath_comparison f k
  rw [generalFixedPathMap_identification, generalFixedPathMap_identification] at h
  apply hb.map_injective
  apply (cancel_mono (δ k).hom).mp
  rw [B.map_comp, Category.assoc, vertex]
  exact h

/-- Transport reflects all the comparison conditions of Theorem E.6. -/
theorem compatible :
    Compatible x y (components F H B L η pos a b δ hb hl x y f) :=
  ⟨source_square F H B L η pos a b δ hb hl x y f,
    target_square F H B L η pos a b δ hb hl x y f,
    pin_square F H B L η pos a b δ hb hl x y f⟩

/-- Theorem E.6, full and faithful comparison of fixed paths under reconstruction.
The preimage operation is applied separately to actual vertex and rule comparisons. -/
def fullyFaithful : (pathMap F H B L η pos a b δ).FullyFaithful where
  preimage {x y} f := assembleHom _ (compatible F H B L η pos a b δ hb hl x y f)
  map_preimage {x y} f :=
    hom_ext (fun i => Core.hom_ext (vertex F H B L η pos a b δ hb hl x y f i))
      (edge F H B L η pos a b δ hb hl x y f)
  preimage_map {x y} f := by
    apply hom_ext
    · intro i
      apply Core.hom_ext
      exact hb.preimage_map (f.fst.vertex i).iso.hom
    · intro i
      exact hl.preimage_map (f.fst.edge i)

end

end SHIGURE.TimedPaths.Transport
