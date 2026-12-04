import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveBase

/-! # The all-length Segal step for semantic changes

Theorem 7.7 is implemented for an arbitrary category, with arbitrary
(noninvertible) semantic edges. The comparison groupoid is taken only after
forming the complete composable-arrow diagram.

## Implementation notes

Splitting keeps the first arrow and the whole remaining diagram. Gluing
composes the first arrow with the specified intermediate isomorphism before
using mathlib's `ComposableArrows.precomp`. Thus the counit retains the
original gluing isomorphism as its first-arrow target comparison. The
inductive `homMkSucc`/`isoMkSucc` API avoids a second finite-path encoding.
-/

universe u v

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory CategoryTheory.Limits

variable (C : Type u) [Category.{v} C]

/-- The first edge of any nonempty chain, including both comparison components. -/
def changeNerveFirst (n : ℕ) : ChangeNerveGroupoid C (n + 1) ⥤ ChangeGroupoid C where
  obj X := change C (X.of.map' 0 1)
  map f := ⟨Arrow.isoMk (f.iso.app 0) (f.iso.app 1)
    (f.iso.hom.naturality _).symm⟩
  map_id _ := by apply Core.hom_ext; apply Arrow.hom_ext <;> rfl
  map_comp _ _ := by apply Core.hom_ext; apply Arrow.hom_ext <;> rfl

/-- The full remaining chain, retaining every invertible natural comparison. -/
def changeNerveTail (n : ℕ) :
    ChangeNerveGroupoid C (n + 1) ⥤ ChangeNerveGroupoid C n :=
  (ComposableArrows.δ₀Functor : ComposableArrows C (n + 1) ⥤ ComposableArrows C n).core

/-- Split an arbitrary chain at its first edge, using the common vertex itself. -/
def changeNerveSplit (n : ℕ) :
    ChangeNerveGroupoid C (n + 2) ⥤ ChangeNervePair C n where
  obj X := ⟨(changeNerveFirst C (n + 1)).obj X,
    (changeNerveTail C (n + 1)).obj X, Iso.refl _⟩
  map f := ⟨(changeNerveFirst C (n + 1)).map f,
    (changeNerveTail C (n + 1)).map f, by
      apply Core.hom_ext
      change (f.iso.app 1).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.iso.app 1).hom
      simp only [Category.comp_id, Category.id_comp]⟩
  map_id _ := CategoricalPullback.hom_ext rfl rfl
  map_comp _ _ := CategoricalPullback.hom_ext rfl rfl

variable {C}

/-- The pullback comparison equation is exactly the square needed for gluing. -/
private theorem glue_first_square {n : ℕ} {X Y : ChangeNervePair C n} (f : X ⟶ Y) :
    (X.fst.of.hom ≫ X.iso.hom.iso.hom) ≫ (f.snd.iso.app 0).hom =
      f.fst.iso.hom.left ≫ (Y.fst.of.hom ≫ Y.iso.hom.iso.hom) := by
  have w := congrArg (fun k : (target C).obj X.fst ⟶
      (changeNerveSource C (n + 1)).obj Y.snd => k.iso.hom) f.w
  change f.fst.iso.hom.right ≫ Y.iso.hom.iso.hom =
    X.iso.hom.iso.hom ≫ (f.snd.iso.app 0).hom at w
  calc
    _ = X.fst.of.hom ≫ (X.iso.hom.iso.hom ≫ (f.snd.iso.app 0).hom) :=
      Category.assoc _ _ _
    _ = X.fst.of.hom ≫ (f.fst.iso.hom.right ≫ Y.iso.hom.iso.hom) := by rw [← w]
    _ = _ := by rw [← Category.assoc, ← Arrow.w f.fst.iso.hom, Category.assoc]

variable (C)

/-- The specified-gluing inverse acts on every comparison, not only objects. -/
def changeNerveGlue (n : ℕ) :
    ChangeNervePair C n ⥤ ChangeNerveGroupoid C (n + 2) where
  obj := changeNerveGlueObj C
  map f := ⟨ComposableArrows.isoMkSucc
    ((Arrow.leftFunc : Arrow C ⥤ C).mapIso f.fst.iso) f.snd.iso
    (glue_first_square f)⟩
  map_id _ := by
    apply Core.hom_ext
    apply ComposableArrows.hom_ext_succ
    · rfl
    · apply NatTrans.ext
      funext i
      rfl
  map_comp _ _ := by
    apply Core.hom_ext
    apply ComposableArrows.hom_ext_succ
    · rfl
    · apply NatTrans.ext
      funext i
      rfl

/-- The unit has identity comparisons at every original vertex. -/
def changeNerveSegalUnitComponent (n : ℕ) (X : ChangeNerveGroupoid C (n + 2)) :
    X ≅ (changeNerveGlue C n).obj ((changeNerveSplit C n).obj X) :=
  Core.isoMk (ComposableArrows.isoMkSucc (Iso.refl _) (Iso.refl _) (by
    change X.of.map' 0 1 ≫ 𝟙 _ = 𝟙 _ ≫ (X.of.map' 0 1 ≫ 𝟙 _)
    simp only [Category.comp_id, Category.id_comp]))

/-- The counit returns the supplied first edge using the original gluing
isomorphism in reverse at its target, and the identity on the whole tail. -/
def changeNerveSegalCounitComponent (n : ℕ) (X : ChangeNervePair C n) :
    (changeNerveSplit C n).obj ((changeNerveGlue C n).obj X) ≅ X :=
  CategoricalPullback.mkIso
    (Core.isoMk (Arrow.isoMk (Iso.refl _) X.iso.hom.iso.symm (by
      change 𝟙 _ ≫ X.fst.of.hom =
        (X.fst.of.hom ≫ X.iso.hom.iso.hom) ≫ X.iso.hom.iso.inv
      simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])))
    (Iso.refl _)
    (by
      apply Core.hom_ext
      change X.iso.hom.iso.inv ≫ X.iso.hom.iso.hom = 𝟙 _ ≫ 𝟙 _
      simp only [Iso.inv_hom_id, Category.id_comp])

/-- Theorem 7.7: the explicit Segal unit is natural on all chain comparisons. -/
def changeNerveSegalUnit (n : ℕ) :
    𝟭 (ChangeNerveGroupoid C (n + 2)) ≅ changeNerveSplit C n ⋙ changeNerveGlue C n :=
  NatIso.ofComponents (changeNerveSegalUnitComponent C n) (by
    intro X Y f
    apply Core.hom_ext
    apply ComposableArrows.hom_ext_succ
    · change (f.iso.app 0).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.iso.app 0).hom
      simp only [Category.comp_id, Category.id_comp]
    · apply NatTrans.ext
      funext i
      change (f.iso.app i.succ).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.iso.app i.succ).hom
      simp only [Category.comp_id, Category.id_comp])

/-- Theorem 7.7: the explicit counit is natural, including the gluing comparison. -/
def changeNerveSegalCounit (n : ℕ) :
    changeNerveGlue C n ⋙ changeNerveSplit C n ≅ 𝟭 (ChangeNervePair C n) :=
  NatIso.ofComponents (changeNerveSegalCounitComponent C n) (by
    intro X Y f
    apply CategoricalPullback.hom_ext
    · apply Core.hom_ext
      apply Arrow.hom_ext
      · change f.fst.iso.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.fst.iso.hom.left
        simp only [Category.comp_id, Category.id_comp]
      · have w := congrArg (fun k : (target C).obj X.fst ⟶
            (changeNerveSource C (n + 1)).obj Y.snd => k.iso.hom) f.w
        change f.fst.iso.hom.right ≫ Y.iso.hom.iso.hom =
          X.iso.hom.iso.hom ≫ (f.snd.iso.app 0).hom at w
        change (f.snd.iso.app 0).hom ≫ Y.iso.hom.iso.inv =
          X.iso.hom.iso.inv ≫ f.fst.iso.hom.right
        apply (cancel_epi X.iso.hom.iso.hom).mp
        calc
          _ = (X.iso.hom.iso.hom ≫ (f.snd.iso.app 0).hom) ≫
              Y.iso.hom.iso.inv := (Category.assoc _ _ _).symm
          _ = (f.fst.iso.hom.right ≫ Y.iso.hom.iso.hom) ≫
              Y.iso.hom.iso.inv := by rw [← w]
          _ = f.fst.iso.hom.right := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = _ := by simp only [Iso.hom_inv_id_assoc]
    · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
      simp only [Category.comp_id, Category.id_comp])

/-- Theorem 7.7, all-length Segal step. No equivalence or fully-faithful
certificate is an input: the inverse and both natural isomorphisms are constructed. -/
def changeNerveSegalStep (n : ℕ) :
    ChangeNerveGroupoid C (n + 2) ≌ ChangeNervePair C n where
  functor := changeNerveSplit C n
  inverse := changeNerveGlue C n
  unitIso := changeNerveSegalUnit C n
  counitIso := changeNerveSegalCounit C n
  functor_unitIso_comp X := by
    apply CategoricalPullback.hom_ext
    · apply Core.hom_ext
      apply Arrow.hom_ext
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
        exact Category.id_comp _
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
        exact Category.id_comp _
    · apply Core.hom_ext
      apply NatTrans.ext
      funext i
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _

/-- Theorem 7.7 indexed by any public degree `n ≥ 2`, with the remaining
factor of length `n - 1` expressed by `ChangeNervePair C (n - 2)`. -/
def changeNerveSegal (n : ℕ) (hn : 2 ≤ n) :
    ChangeNerveGroupoid C n ≌ ChangeNervePair C (n - 2) := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero => omega
      | succ k =>
          simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_sub_cancel] using
            changeNerveSegalStep C k

/-- Every glued comparison begins with the supplied first-edge source comparison. -/
theorem changeNerveGlue_comparison_zero {n : ℕ} {X Y : ChangeNervePair C n} (f : X ⟶ Y) :
    (((changeNerveGlue C n).map f).iso.app 0).hom = f.fst.iso.hom.left := rfl

/-- Every remaining comparison component is precisely the original tail component. -/
theorem changeNerveGlue_comparison_succ {n : ℕ} {X Y : ChangeNervePair C n}
    (f : X ⟶ Y) (i : Fin (n + 2)) :
    (((changeNerveGlue C n).map f).iso.app i.succ).hom = (f.snd.iso.app i).hom := by
  rcases i with ⟨i, hi⟩
  rfl

/-- The first glued edge contains the original edge followed by the specified gluing. -/
theorem changeNerveGlue_first {n : ℕ} (X : ChangeNervePair C n) :
    ((changeNerveGlue C n).obj X).of.map' 0 1 =
      X.fst.of.hom ≫ X.iso.hom.iso.hom := rfl

/-- Every tail vertex survives the gluing construction itself. -/
theorem changeNerveGlue_tail {n : ℕ} (X : ChangeNervePair C n) :
    ((changeNerveGlue C n).obj X).of.δ₀ = X.snd.of := rfl

/-- The recovered first-edge target comparison reads precisely the supplied
intermediate identification, so nonidentity gluing is retained. -/
theorem changeNerveSegalCounit_gluing {n : ℕ} (X : ChangeNervePair C n) :
    (changeNerveSegalCounitComponent C n X).hom.fst.iso.hom.right =
      X.iso.hom.iso.inv := rfl

/-- The glued long edge to any positive tail vertex uses the specified
intermediate identification before the original tail long edge. -/
theorem changeNerveGlue_longEdge {n : ℕ} (X : ChangeNervePair C n)
    (j : ℕ) (hj : j + 2 < n + 2 + 1) :
    ((changeNerveGlue C n).obj X).of.map' 0 (j + 2) =
      (X.fst.of.hom ≫ X.iso.hom.iso.hom) ≫ X.snd.of.map' 0 (j + 1) := rfl

end SHIGURE.SemanticChanges
