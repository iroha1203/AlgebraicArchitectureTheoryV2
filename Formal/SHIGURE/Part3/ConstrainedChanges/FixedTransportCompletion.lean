import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase
import Formal.SHIGURE.Part3.ConstrainedChanges.TransportTriangleDiagrams
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-! # Fixed cospans and the full fiber of arbitrary transport maps

Construction 8.17 specializes Definition 8.11 to the genuine shape `Fin 3`.
The fixed subdiagram is the walking cospan D → X₀ ← X₁, and the missing
edge D → X₁ is arbitrary. A completion's entire specified identification α
normalizes that edge. All comparisons in the completion fiber preserve the
normalized map, rather than merely its value at one state.
-/

universe u v

noncomputable section

namespace SHIGURE.ConstrainedChanges.FixedTransportCompletion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- The fixed subshape includes all vertices and exactly the inclusion and semantic edges. -/
def fixedShape : WalkingCospan ⥤ Fin 3 :=
  cospan (homOfLE (show (0 : Fin 3) ≤ 2 by decide))
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide))

/-- Theorem 8.12's actual completion fiber for the fixed h and domain inclusion. -/
abbrev Completion {D X₀ X₁ : C} (h : X₁ ⟶ X₀) (i : D ⟶ X₀) :=
  DiagramCompletion fixedShape (cospan i h)

/-- The three components of the given α conjugate the missing edge into its fixed fiber. -/
def normalize {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (d : Completion h i) : Transport h i :=
  let α := fixedIdentification fixedShape (cospan i h) d
  ((TransportDiagrams.toTriangle (C := C)).obj d.fst.of).transport.conjugate
    (α.app .left) (α.app .one) (α.app .right)
    (α.hom.naturality WalkingCospan.Hom.inr).symm
    (α.hom.naturality WalkingCospan.Hom.inl).symm

/-- The normalized lift uses the supplied domain and new-state identifications themselves. -/
theorem normalize_map {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (d : Completion h i) :
    (normalize d).map =
      (fixedIdentification fixedShape (cospan i h) d).inv.app .left ≫
        d.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
          (fixedIdentification fixedShape (cospan i h) d).hom.app .right := rfl

/-- Every comparison preserves the normalized arbitrary lift, using the whole α equation. -/
theorem normalize_comparison {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    {d e : Completion h i} (f : d ⟶ e) : normalize d = normalize e := by
  let α := fixedIdentification fixedShape (cospan i h) d
  let α' := fixedIdentification fixedShape (cospan i h) e
  have left : f.fst.iso.hom.app 0 ≫ α'.hom.app .left = α.hom.app .left :=
    congrArg (fun a => a.hom.app WalkingCospan.left)
      (diagramCompletion_comparison fixedShape (cospan i h) f)
  have right : f.fst.iso.hom.app 1 ≫ α'.hom.app .right = α.hom.app .right :=
    congrArg (fun a => a.hom.app WalkingCospan.right)
      (diagramCompletion_comparison fixedShape (cospan i h) f)
  have inverse_left : α.inv.app .left ≫ f.fst.iso.hom.app 0 = α'.inv.app .left := by
    apply (cancel_mono (α'.hom.app .left)).mp
    rw [Category.assoc, left, α.inv_hom_id_app, α'.inv_hom_id_app]
  apply Transport.ext
  rw [normalize_map, normalize_map]
  change α.inv.app .left ≫ d.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫ α.hom.app .right =
    α'.inv.app .left ≫ e.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫ α'.hom.app .right
  have square :
      d.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫ f.fst.iso.hom.app 1 =
        f.fst.iso.hom.app 0 ≫ e.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) :=
    f.fst.iso.hom.naturality _
  calc
    _ = α.inv.app .left ≫ d.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
        (f.fst.iso.hom.app 1 ≫ α'.hom.app .right) := by rw [right]
    _ = α.inv.app .left ≫ (d.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫ f.fst.iso.hom.app 1) ≫
        α'.hom.app .right := by simp only [Category.assoc]
    _ = α.inv.app .left ≫ (f.fst.iso.hom.app 0 ≫ e.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) ≫
        α'.hom.app .right := congrArg (fun q => α.inv.app .left ≫ q ≫ α'.hom.app .right) square
    _ = (α.inv.app .left ≫ f.fst.iso.hom.app 0) ≫ e.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
        α'.hom.app .right := by simp only [Category.assoc]
    _ = _ := by rw [inverse_left]

/-- A completion determines an object of the discrete full-map fiber. -/
def toFiber {D X₀ X₁ : C} (h : X₁ ⟶ X₀) (i : D ⟶ X₀) :
    Completion h i ⥤ Discrete (Transport h i) where
  obj d := ⟨normalize d⟩
  map f := eqToHom (congrArg Discrete.mk (normalize_comparison f))

/-- Insert a genuine transport as a diagram with its two fixed edges identified by α. -/
def ofTransport {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (m : Transport h i) : Completion h i :=
  diagramCompletionObj fixedShape (cospan i h)
    (ComposableArrows.mk₂ m.map h)
    (cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using m.comm)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl))

/-- Normalization recovers the exact original map in its full set-theoretic fiber. -/
theorem normalize_ofTransport {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (m : Transport h i) : normalize (ofTransport m) = m := by
  apply Transport.ext
  change 𝟙 _ ≫ m.map ≫ 𝟙 _ = m.map
  simp only [Category.id_comp, Category.comp_id]

/-- Equal normalized arrows recover the naturality square between the original vertices. -/
private theorem square_of_normalized {A B A' B' X Y : C}
    (a : A ≅ X) (b : B ≅ Y) (a' : A' ≅ X) (b' : B' ≅ Y)
    (f : A ⟶ B) (g : A' ⟶ B')
    (same : a.inv ≫ f ≫ b.hom = a'.inv ≫ g ≫ b'.hom) :
    f ≫ (b.hom ≫ b'.inv) = (a.hom ≫ a'.inv) ≫ g := by
  calc
    _ = a.hom ≫ (a.inv ≫ f ≫ b.hom) ≫ b'.inv := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = a.hom ≫ (a'.inv ≫ g ≫ b'.hom) ≫ b'.inv := by rw [same]
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Two diagrams identified with the same fixed edge have the required comparison square. -/
private theorem square_over_fixed {A B A' B' X Y : C}
    (a : A ≅ X) (b : B ≅ Y) (a' : A' ≅ X) (b' : B' ≅ Y)
    (f : A ⟶ B) (g : A' ⟶ B') (fixed : X ⟶ Y)
    (hf : f ≫ b.hom = a.hom ≫ fixed) (hg : g ≫ b'.hom = a'.hom ≫ fixed) :
    f ≫ (b.hom ≫ b'.inv) = (a.hom ≫ a'.inv) ≫ g := by
  apply (cancel_mono b'.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hg, Iso.inv_hom_id_assoc]
  exact hf

/-- All comparison components are forced by the supplied fixed identifications. -/
theorem comparison_ext {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    {d e : Completion h i} (f g : d ⟶ e) : f = g := by
  have component (k : WalkingCospan) :
      f.fst.iso.hom.app (fixedShape.obj k) = g.fst.iso.hom.app (fixedShape.obj k) := by
    apply (cancel_mono ((fixedIdentification fixedShape (cospan i h) e).hom.app k)).mp
    exact (congrArg (fun a => a.hom.app k)
      (diagramCompletion_comparison fixedShape (cospan i h) f)).trans
      (congrArg (fun a => a.hom.app k)
        (diagramCompletion_comparison fixedShape (cospan i h) g)).symm
  apply CategoricalPullback.hom_ext
  · apply Core.hom_ext
    exact ComposableArrows.hom_ext₂ (component .left) (component .right) (component .one)
  · exact Subsingleton.elim _ _

/-- Equal full-map fiber elements produce the original natural comparison,
whose vertices are exactly α followed by the inverse of α'. -/
def comparisonOfNormalizeEq {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    {d e : Completion h i} (same : normalize d = normalize e) : d ⟶ e := by
  let α := fixedIdentification fixedShape (cospan i h) d
  let α' := fixedIdentification fixedShape (cospan i h) e
  have lifted : α.inv.app .left ≫ d.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
      α.hom.app .right =
      α'.inv.app .left ≫ e.fst.of.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
        α'.hom.app .right := congrArg Transport.map same
  let β : d.fst.of ≅ e.fst.of := ComposableArrows.isoMk₂
    (α.app .left ≪≫ (α'.app .left).symm)
    (α.app .right ≪≫ (α'.app .right).symm)
    (α.app .one ≪≫ (α'.app .one).symm)
    (square_of_normalized (α.app .left) (α.app .right) (α'.app .left) (α'.app .right)
      _ _ lifted)
    (square_over_fixed (α.app .right) (α.app .one) (α'.app .right) (α'.app .one)
      _ _ h (α.hom.naturality WalkingCospan.Hom.inr)
      (α'.hom.naturality WalkingCospan.Hom.inr))
  refine endpointFiberHom (diagramRestriction fixedShape) (Core.mk (cospan i h)) ⟨β⟩ ?_
  apply Core.hom_ext
  apply NatTrans.ext
  funext k
  rcases k with (_ | _ | _)
  · change (α.hom.app .one ≫ α'.inv.app .one) ≫ α'.hom.app .one = α.hom.app .one
    rw [Category.assoc, α'.inv_hom_id_app, Category.comp_id]
  · change (α.hom.app .left ≫ α'.inv.app .left) ≫ α'.hom.app .left = α.hom.app .left
    rw [Category.assoc, α'.inv_hom_id_app, Category.comp_id]
  · change (α.hom.app .right ≫ α'.inv.app .right) ≫ α'.hom.app .right = α.hom.app .right
    rw [Category.assoc, α'.inv_hom_id_app, Category.comp_id]

/-- Every actual completion comparison is recovered, with all three original components. -/
theorem comparisonOfNormalizeEq_eq {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    {d e : Completion h i} (f : d ⟶ e) :
    comparisonOfNormalizeEq (normalize_comparison f) = f := comparison_ext _ _

/-- The explicit inverse sends each arbitrary lift to its original three-vertex diagram. -/
def fromFiber {D X₀ X₁ : C} (h : X₁ ⟶ X₀) (i : D ⟶ X₀) :
    Discrete (Transport h i) ⥤ Completion h i := Discrete.functor ofTransport

/-- The fixed triangle completion groupoid is equivalent to the entire map fiber.
The unit retains every supplied identification and the inverse is `ofTransport`. -/
def equivalence {D X₀ X₁ : C} (h : X₁ ⟶ X₀) (i : D ⟶ X₀) :
    Completion h i ≌ Discrete (Transport h i) where
  functor := toFiber h i
  inverse := fromFiber h i
  unitIso := NatIso.ofComponents (fun d =>
    asIso (comparisonOfNormalizeEq (normalize_ofTransport (normalize d)).symm))
    (by intros; apply comparison_ext)
  counitIso := NatIso.ofComponents (fun m =>
    eqToIso (congrArg Discrete.mk (normalize_ofTransport m.as)))
    (by intros; apply Subsingleton.elim)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Monicity is imposed only on the given inclusion, after α normalization. -/
def asStateTransport {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀} [Mono i]
    (d : Completion h i) : StateTransportGroupoid C := subsetTransportObj h i (normalize d)

/-- The normalized groupoid object keeps the original fixed inclusion. -/
theorem asStateTransport_inclusion {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀} [Mono i]
    (d : Completion h i) : (asStateTransport d).of.obj.inclusion = i := rfl

end SHIGURE.ConstrainedChanges.FixedTransportCompletion
