import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionPresentation

/-! # Restriction along a commuting square of diagram shapes

No fullness condition on either shape functor is needed. The commuting
square is used on every component of the fixed natural identification.
Identity, composition, and postcomposition comparisons are actual natural
isomorphisms of the full completion groupoids.

## Implementation notes

The input square is a natural isomorphism, so restriction uses whiskering
and associators. Literal equality of the two shape composites would impose
an unnecessary choice of presentation and obscure the composition comparison.
-/

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ u₆ v₆ u₇ v₇
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
variable {J : Type u} [Category.{v} J] {K : Type u₁} [Category.{v₁} K]
  {A : Type u₂} [Category.{v₂} A]
  {J' : Type u₃} [Category.{v₃} J'] {K' : Type u₄} [Category.{v₄} K']

/-- Generic unit normalization for the fixed-square comparison in shape restriction. -/
private theorem shape_move_unit {C : Type*} [Category* C] {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ (𝟙 b ≫ g) = 𝟙 a ≫ (f ≫ g) := by
  simp only [CategoryTheory.Category.id_comp]

/-- Generic unit normalization for naturality of the identity shape restriction. -/
private theorem shape_identity_comparison {C : Type*} [Category* C] {a b : C}
    (f : a ⟶ b) : f ≫ 𝟙 b = 𝟙 a ≫ f := by
  simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

/-- Generic unit normalization for the fixed identification of a composite shape restriction. -/
private theorem shape_composite_units {C : Type*} [Category* C] {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) :
    𝟙 a ≫ (𝟙 a ≫ (f ≫ (𝟙 b ≫ g))) = 𝟙 a ≫ (f ≫ g) := by
  simp only [CategoryTheory.Category.id_comp]

/-- Generic unit normalization for the exchange of shape restriction with meaning transport. -/
private theorem shape_composite_units_twice {C : Type*} [Category* C] {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) :
    𝟙 a ≫ (𝟙 a ≫ (f ≫ (𝟙 b ≫ g))) = 𝟙 a ≫ (𝟙 a ≫ (f ≫ g)) := by
  simp only [CategoryTheory.Category.id_comp]

/-- The fixed-shape restriction square, including its actual comparison. -/
def diagramShapeRestrictionIso (ι : K ⥤ J) (ι' : K' ⥤ J')
    (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L) :
    ((whiskeringLeft J' J A).obj L).core ⋙ diagramRestriction ι' ≅
      diagramRestriction ι ⋙ ((whiskeringLeft K' K A).obj l).core :=
  NatIso.ofComponents (fun D => Core.isoMk
    ((Functor.associator ι' L D.of).symm ≪≫ isoWhiskerRight e.symm D.of ≪≫
      Functor.associator l ι D.of)) (by
        intro D E β
        apply Core.hom_ext
        ext k
        simp
        change β.iso.hom.app (L.obj (ι'.obj k)) ≫
          (𝟙 _ ≫ E.of.map (e.inv.app k)) =
            𝟙 _ ≫ (β.iso.hom.app (L.obj (ι'.obj k)) ≫ E.of.map (e.inv.app k))
        exact shape_move_unit _ _)

/-- Restrict all completions and all comparisons along a shape square. -/
def diagramCompletionShapeRestriction (ι : K ⥤ J) (ι' : K' ⥤ J')
    (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L) (d : K ⥤ A) :
    DiagramCompletion ι d ⥤ DiagramCompletion ι' (l ⋙ d) :=
  endpointFiberMap (((whiskeringLeft J' J A).obj L).core)
    (((whiskeringLeft K' K A).obj l).core)
    (diagramShapeRestrictionIso ι ι' L l e) (Core.mk d) (Core.mk (l ⋙ d)) (Iso.refl _)

/-- Shape restriction reads every original fixed component through the square. -/
theorem diagramCompletionShapeRestriction_fixed (ι : K ⥤ J) (ι' : K' ⥤ J')
    (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L) (d : K ⥤ A)
    (x : DiagramCompletion ι d) (k : K') :
    (fixedIdentification ι' (l ⋙ d)
      ((diagramCompletionShapeRestriction ι ι' L l e d).obj x)).hom.app k =
      x.fst.of.map (e.inv.app k) ≫ (fixedIdentification ι d x).hom.app (l.obj k) := by
  simp [fixedIdentification, diagramCompletionShapeRestriction, endpointFiberMap,
    diagramShapeRestrictionIso]

/-- Restriction lemma for Theorem 8.12. The commuting square aligns the fixed shapes, leaving
precomposition by the ambient shape functor on comparison components. -/
theorem diagramCompletionShapeRestriction_map (ι : K ⥤ J) (ι' : K' ⥤ J')
    (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L) (d : K ⥤ A)
    {x y : DiagramCompletion ι d} (f : x ⟶ y) :
    ((diagramCompletionShapeRestriction ι ι' L l e d).map f).fst.iso =
      isoWhiskerLeft L f.fst.iso := rfl

/-- Restriction along identity shapes agrees with identity, after the
canonical identification of the fixed diagram. -/
def diagramCompletionShapeRestrictionId (ι : K ⥤ J) (d : K ⥤ A) :
    diagramCompletionShapeRestriction ι ι (𝟭 J) (𝟭 K)
      (Functor.leftUnitor ι ≪≫ (Functor.rightUnitor ι).symm) d ⋙
        diagramCompletionChangeFixed ι (Functor.leftUnitor d) ≅
          𝟭 (DiagramCompletion ι d) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Core.isoMk (Functor.leftUnitor x.fst.of)) (Iso.refl _) (by
      apply Core.hom_ext
      ext k
      simp [diagramCompletionShapeRestriction, endpointFiberMap,
        diagramShapeRestrictionIso, diagramCompletionChangeFixed])) (by
          intro x y f
          apply CategoricalPullback.hom_ext
          · apply Core.hom_ext
            ext j
            simp [diagramCompletionShapeRestriction, endpointFiberMap]
            change f.fst.iso.hom.app j ≫ 𝟙 _ = 𝟙 _ ≫ f.fst.iso.hom.app j
            exact shape_identity_comparison _
          · apply Subsingleton.elim)

variable {J'' : Type u₅} [Category.{v₅} J''] {K'' : Type u₆} [Category.{v₆} K'']

/-- Pasting two commuting shape squares, with their actual associators. -/
def diagramShapeSquareComp (ι : K ⥤ J) (ι' : K' ⥤ J') (ι'' : K'' ⥤ J'')
    (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L)
    (M : J'' ⥤ J') (m : K'' ⥤ K') (f : m ⋙ ι' ≅ ι'' ⋙ M) :
    (m ⋙ l) ⋙ ι ≅ ι'' ⋙ (M ⋙ L) :=
  Functor.associator m l ι ≪≫ isoWhiskerLeft m e ≪≫
    (Functor.associator m ι' L).symm ≪≫ isoWhiskerRight f L ≪≫
      Functor.associator ι'' M L

/-- One composite restriction and two successive restrictions are naturally
isomorphic, including the associator on the transported fixed diagram. -/
def diagramCompletionShapeRestrictionComp
    (ι : K ⥤ J) (ι' : K' ⥤ J') (ι'' : K'' ⥤ J'')
    (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L)
    (M : J'' ⥤ J') (m : K'' ⥤ K') (f : m ⋙ ι' ≅ ι'' ⋙ M) (d : K ⥤ A) :
    diagramCompletionShapeRestriction ι ι'' (M ⋙ L) (m ⋙ l)
      (diagramShapeSquareComp ι ι' ι'' L l e M m f) d ⋙
        diagramCompletionChangeFixed ι'' (Functor.associator m l d) ≅
    diagramCompletionShapeRestriction ι ι' L l e d ⋙
      diagramCompletionShapeRestriction ι' ι'' M m f (l ⋙ d) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Core.isoMk (Functor.associator M L x.fst.of)) (Iso.refl _) (by
      apply Core.hom_ext
      ext k
      simp [diagramCompletionShapeRestriction, endpointFiberMap,
        diagramShapeRestrictionIso, diagramCompletionChangeFixed,
        diagramShapeSquareComp, Category.assoc]
      change 𝟙 _ ≫ (𝟙 _ ≫ (x.fst.of.map (L.map (f.inv.app k)) ≫
        (𝟙 _ ≫ (x.fst.of.map (e.inv.app (m.obj k)) ≫
          x.iso.hom.iso.hom.app (l.obj (m.obj k)))))) =
            𝟙 _ ≫ (x.fst.of.map (L.map (f.inv.app k)) ≫
              (x.fst.of.map (e.inv.app (m.obj k)) ≫
                x.iso.hom.iso.hom.app (l.obj (m.obj k))))
      exact shape_composite_units _ _)) (by
          intro x y β
          apply CategoricalPullback.hom_ext
          · apply Core.hom_ext
            ext j
            simp [diagramCompletionShapeRestriction, endpointFiberMap]
            change β.fst.iso.hom.app (L.obj (M.obj j)) ≫ 𝟙 _ =
              β.fst.iso.hom.app (L.obj (M.obj j))
            exact CategoryTheory.Category.comp_id _
          · apply Subsingleton.elim)

variable {B : Type u₇} [Category.{v₇} B]

/-- Meaning-functor transport commutes with shape restriction. The fixed
identification and all comparison arrows participate in this natural iso. -/
def diagramCompletionShapePostcompose
    (ι : K ⥤ J) (ι' : K' ⥤ J')
    (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L)
    (d : K ⥤ A) (F : A ⥤ B) :
    (diagramCompletionShapeRestriction ι ι' L l e d ⋙
      diagramCompletionPostcompose ι' (l ⋙ d) F) ⋙
        diagramCompletionChangeFixed ι' (Functor.associator l d F) ≅
    diagramCompletionPostcompose ι d F ⋙
      diagramCompletionShapeRestriction ι ι' L l e (d ⋙ F) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Core.isoMk (Functor.associator L x.fst.of F)) (Iso.refl _) (by
      apply Core.hom_ext
      ext k
      simp [diagramCompletionShapeRestriction, diagramCompletionPostcompose,
        endpointFiberMap, diagramShapeRestrictionIso, diagramPostcomposeRestrictionIso,
        diagramCompletionChangeFixed, Category.assoc]
      change 𝟙 _ ≫ (𝟙 _ ≫ (F.map (x.fst.of.map (e.inv.app k)) ≫
        (𝟙 _ ≫ F.map (x.iso.hom.iso.hom.app (l.obj k))))) =
          𝟙 _ ≫ (F.map (𝟙 _) ≫ (F.map (x.fst.of.map (e.inv.app k)) ≫
            F.map (x.iso.hom.iso.hom.app (l.obj k))))
      rw [CategoryTheory.Functor.map_id]
      exact shape_composite_units_twice _ _)) (by
          intro x y β
          apply CategoricalPullback.hom_ext
          · apply Core.hom_ext
            ext j
            simp [diagramCompletionShapeRestriction, diagramCompletionPostcompose,
              endpointFiberMap]
            change F.map (β.fst.iso.hom.app (L.obj j)) ≫ 𝟙 _ =
              𝟙 _ ≫ F.map (β.fst.iso.hom.app (L.obj j))
            exact shape_identity_comparison _
          · apply Subsingleton.elim)

end SHIGURE.ConstrainedChanges
