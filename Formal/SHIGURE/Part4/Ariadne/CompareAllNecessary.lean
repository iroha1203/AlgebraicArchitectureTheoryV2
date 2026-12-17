import Formal.SHIGURE.Part4.Ariadne.CompareLowPositive
import Formal.SHIGURE.Part4.Ariadne.CompareLowZero

/-! # The necessary cohomology conditions in Theorem 11.22

Arrows out of the zero repair detect both closed degree-zero labels and
exact degree-one cochains. To detect exactness in degree two we vary the
defect over all cocycles, as in the first condition of the theorem.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory HomologicalComplex
universe u
variable {C D : CochainComplex Ab.{u} ℕ} (F : C ⟶ D)

/-- Fullness of `compare` at defect zero in Theorem 11.22 lifts a given
primitive of the image of a cocycle, preserving the entire label. -/
theorem lift_from_zero [(compare F 0).Full] (z : C.X 1) (hz : C.d 1 2 z = 0)
    (b : D.X 0) (hb : D.d 0 1 b = F.f 1 z) :
    ∃ a : C.X 0, C.d 0 1 a = z ∧ F.f 0 a = b := by
  let x : Object C 0 := ⟨0, by rw [map_zero, neg_zero]⟩
  let y : Object C 0 := ⟨z, by rw [hz, neg_zero]⟩
  let g : (compare F 0).obj x ⟶ (compare F 0).obj y := ⟨b, by
    change F.f 1 z = F.f 1 0 + D.d 0 1 b
    rw [map_zero, zero_add, hb]⟩
  obtain ⟨f, hf⟩ := (compare F 0).map_surjective (X := x) (Y := y) g
  have e := f.target
  change z = 0 + C.d 0 1 f.label at e
  rw [zero_add] at e
  exact ⟨f.label, e.symm, congrArg Move.label hf⟩

/-- In Theorem 11.22 the fully faithful comparison at zero is bijective
on loops of the zero repair. These are the labels in `zero_iff`. -/
theorem iso_zero_of_compare [(compare F 0).Full] [(compare F 0).Faithful] :
    IsIso (homologyMap F 0) := by
  apply (zero_iff F).mpr
  constructor
  · let x : Object C 0 := ⟨0, by rw [map_zero, neg_zero]⟩
    let loop (z : Cocycles C 0) : x ⟶ x :=
      ⟨z.val, by rw [show C.d 0 1 z.val = 0 from z.property, add_zero]⟩
    intro a b e
    have he : (compare F 0).map (loop a) = (compare F 0).map (loop b) :=
      Move.ext (congrArg Subtype.val e)
    exact Subtype.ext (congrArg Move.label ((compare F 0).map_injective he))
  · intro b
    have hb : D.d 0 1 b.val = F.f 1 0 := by
      rw [map_zero]
      exact b.property
    obtain ⟨a, ha, e⟩ := lift_from_zero F 0 (map_zero _) b.val hb
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩

/-- For Theorem 11.22, fullness of `compare` at zero detects exact
differences and essential surjectivity lifts every degree-one class. -/
theorem iso_one_of_compare [(compare F 0).Full] [(compare F 0).EssSurj] :
    IsIso (homologyMap F 1) := by
  rw [iso_iff]
  refine ⟨(injective_iff F 0).mpr ?_, (surjective_iff F 0).mpr ?_⟩
  · rintro z ⟨b, hb⟩
    obtain ⟨a, ha, _⟩ := lift_from_zero F z.val z.property b hb
    exact ⟨a, ha⟩
  · intro w
    let y : Object D (F.f 2 0) := ⟨w.val, by
      rw [map_zero, neg_zero]
      exact w.property⟩
    let x := (compare F 0).objPreimage y
    let g : (compare F 0).obj x ⟶ y := ((compare F 0).objObjPreimageIso y).hom
    have hx : C.d 1 2 x.value = 0 := x.law.trans neg_zero
    exact ⟨⟨x.value, hx⟩, g.label, g.target⟩

/-- Necessity in Theorem 11.22. For each closed defect killed on
cohomology, the negative of a target primitive is a repair. Its preimage
supplies a source primitive, completing the two tests at defect zero. -/
theorem necessary (h : ∀ δ : C.X 2, C.d 2 3 δ = 0 → (compare F δ).IsEquivalence) :
    IsIso (homologyMap F 0) ∧ IsIso (homologyMap F 1) ∧ Mono (homologyMap F 2) := by
  haveI := h 0 (map_zero _)
  refine ⟨iso_zero_of_compare F, iso_one_of_compare F,
    (AddCommGrpCat.mono_iff_injective _).mpr ((injective_iff F 1).mpr ?_)⟩
  rintro z ⟨b, hb⟩
  haveI := h z.val z.property
  let y : Object D (F.f 2 z.val) := ⟨-b, by rw [map_neg, hb]⟩
  let x := (compare F z.val).objPreimage y
  exact ⟨-x.value, by rw [map_neg, x.law, neg_neg]⟩

end SHIGURE.Ariadne.Recovery
