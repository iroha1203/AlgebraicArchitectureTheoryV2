import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Types.Basic

/-! # Keeping carrier names alongside a presentation by tests

## Implementation notes

In Setting 22.4 primitive predicates may refer to the chosen names. The
affine test and projective presentations of Theorem 22.2a return the
same carriers up to isomorphism. Passing to isomorphism classes could
therefore identify inputs which an independent predicate separates.
Use mathlib's categorical pullback of two table categories. A record
supplies the original named tables, arbitrary test tables and the two
inverse comparison graphs, before testing admissibility. There is no
semantic model or solution in the record. The commuting square determines
each of the two arrow components from the other.
-/

noncomputable section

universe u v w z r s

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits

namespace Named

variable {C : Type w} [Category.{z} C] {D : Type r} [Category.{s} D]

/-- The independent names and test tables, joined by their specified identification. -/
abbrev Tables (F : C ⥤ D) := CategoricalPullback F (𝟭 D)

section Checks

/-- The same Boolean carrier in the two table positions. -/
private def pair : Tables (𝟭 Type) := ⟨Bool, Bool, Iso.refl _⟩

/-- Identity graphs commute. Changing the second graph alone breaks the square. -/
theorem square_test :
    (∃ f : pair ⟶ pair, f.fst = 𝟙 _ ∧ f.snd = 𝟙 _) ∧
      ¬ ∃ f : pair ⟶ pair, f.fst = 𝟙 _ ∧ f.snd = asHom Bool.not := by
  refine ⟨⟨𝟙 _, rfl, rfl⟩, ?_⟩
  rintro ⟨f, h, k⟩
  have e := f.w
  rw [h, k] at e
  exact Bool.false_ne_true (congrArg (fun g : Bool ⟶ Bool => g false) e)

/-- All input names are isomorphic, so sending both to false gives an equivalence. -/
private def collapse : Codiscrete Bool ≌ Codiscrete Bool :=
  let F := (Functor.const (Codiscrete Bool)).obj (Codiscrete.mk false)
  CategoryTheory.Equivalence.mk F F Codiscrete.natIso Codiscrete.natIso

/-- No predicate on the second component alone can distinguish the two names. -/
theorem test_names :
    ¬ ∃ q : Codiscrete Bool → Prop, ∀ x : Codiscrete Bool,
      x.as = true ↔ q (collapse.functor.obj x) := by
  rintro ⟨q, h⟩
  exact Bool.false_ne_true ((h ⟨false⟩).mpr ((h ⟨true⟩).mp rfl))

end Checks

variable {X : Type u} [Category.{v} X] (S : X ≌ C) (G : X ≌ D)

/-- The actual test graphs join the original tables, with the prescribed round trip on names. -/
def reading : X ⥤ Tables (S.inverse ⋙ G.functor) where
  obj x := ⟨S.functor.obj x, G.functor.obj x, G.functor.mapIso (S.unitIso.symm.app x)⟩
  map {x y} f := ⟨S.functor.map f, G.functor.map f, by
    change G.functor.map (S.inverse.map (S.functor.map f)) ≫ G.functor.map (S.unitInv.app y) =
      G.functor.map (S.unitInv.app x) ≫ G.functor.map f
    rw [← G.functor.map_comp, ← G.functor.map_comp]
    exact congrArg G.functor.map (S.unitIso.inv.naturality f)⟩
  map_id _ := CategoricalPullback.hom_ext (S.functor.map_id _) (G.functor.map_id _)
  map_comp _ _ := CategoricalPullback.hom_ext (S.functor.map_comp _ _) (G.functor.map_comp _ _)

/-- Before imposing any admissibility conditions, the chosen presentation
still distinguishes the two names even though its test coordinate is constant. -/
theorem recovery_test :
    let N := reading CategoryTheory.Equivalence.refl collapse
    (N.obj ⟨true⟩).fst.as = true ∧ (N.obj ⟨false⟩).fst.as ≠ true ∧
      (N.obj ⟨true⟩).snd = (N.obj ⟨false⟩).snd :=
  ⟨rfl, Bool.false_ne_true, rfl⟩

section Projections

variable (F : C ⥤ D)

/-- The test arrow is determined by the original graph and the two identifications. -/
def names : (CategoricalPullback.π₁ F (𝟭 D)).FullyFaithful where
  preimage {x y} f := ⟨f, x.iso.inv ≫ F.map f ≫ y.iso.hom, by
    rw [Functor.id_map, Iso.hom_inv_id_assoc]⟩
  map_preimage _ := rfl
  preimage_map {x y} f := CategoricalPullback.hom_ext rfl (by
    change x.iso.inv ≫ F.map f.fst ≫ y.iso.hom = f.snd
    rw [f.w, Iso.inv_hom_id_assoc, Functor.id_map])

/-- Conversely the test arrow recovers the unique original graph. -/
def tests [F.Full] [F.Faithful] : (CategoricalPullback.π₂ F (𝟭 D)).FullyFaithful where
  preimage {x y} g := ⟨F.preimage (x.iso.hom ≫ g ≫ y.iso.inv), g, by
    rw [F.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Functor.id_map]⟩
  map_preimage _ := rfl
  preimage_map {x y} f := CategoricalPullback.hom_ext (by
    apply F.map_injective
    change F.map (F.preimage (x.iso.hom ≫ f.snd ≫ y.iso.inv)) = F.map f.fst
    rw [F.map_preimage, ← Category.assoc]
    have e : F.map f.fst ≫ y.iso.hom = x.iso.hom ≫ f.snd := f.w
    rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]) rfl

/-- Every test table occurs with some choice of name when these table
presentations are equivalent. Forgetting that name loses no comparisons. -/
theorem forget_isEquivalence [F.IsEquivalence] :
    (CategoricalPullback.π₂ F (𝟭 D)).IsEquivalence where
  full := (tests F).full
  faithful := (tests F).faithful
  essSurj := ⟨fun y => ⟨⟨F.objPreimage y, y, F.objObjPreimageIso y⟩, ⟨Iso.refl _⟩⟩⟩

end Projections

/-- Assemble using the first, name-preserving table. -/
def assembly : Tables (S.inverse ⋙ G.functor) ⥤ X :=
  CategoricalPullback.π₁ _ _ ⋙ S.inverse

/-- Naturality of the original name comparison uniquely determines naturality
on the other component by faithfulness of the first projection. -/
private def restored : assembly S G ⋙ reading S G ≅ 𝟭 _ :=
  let L := names (S.inverse ⋙ G.functor)
  NatIso.ofComponents (fun x => L.preimageIso (S.counitIso.app x.fst)) (by
    intro x y f
    apply L.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.preimageIso_hom, L.map_preimage, L.map_preimage]
    exact S.counitIso.hom.naturality f.fst)

/-- An equivalence of the actual category with the joined tables of Theorem 22.5. -/
def equivalence : X ≌ Tables (S.inverse ⋙ G.functor) :=
  CategoryTheory.Equivalence.mk (reading S G) (assembly S G) S.unitIso (restored S G)

/-- The mode for arbitrary tests on named records. -/
def row : Row X := Row.ofEquivalence (equivalence S G)

/-- Only the original names control the native round trip. -/
theorem recovery (e : S.functor ⋙ S.inverse = 𝟭 X) :
    (row S G).reading.functor ⋙ (row S G).reading.inverse = 𝟭 X := e

/-- Forgetting the extra names returns the original test reading as a functor. -/
theorem projection :
    (row S G).reading.functor ⋙ CategoricalPullback.π₂ (S.inverse ⋙ G.functor) (𝟭 D) =
      G.functor := rfl

/-- For any two local tables, a test comparison has a unique compatible
name component with the prescribed square, without any test on admissibility. -/
theorem unique_name {a b : Tables (S.inverse ⋙ G.functor)} (g : a.snd ⟶ b.snd) :
    ∃! f : a.fst ⟶ b.fst,
      G.functor.map (S.inverse.map f) ≫ b.iso.hom = a.iso.hom ≫ g := by
  let K := tests (S.inverse ⋙ G.functor)
  let p := K.preimage (X := a) (Y := b) g
  refine ⟨p.fst, p.w, fun f hf => ?_⟩
  have e : (⟨f, g, hf⟩ : a ⟶ b) = p := K.map_injective rfl
  exact congrArg CategoricalPullback.Hom.fst e

end Named

end SHIGURE.Reconstruction.Relative
