import Formal.SHIGURE.Part4.Ariadne.CompareLowZero
import Formal.SHIGURE.Part4.Ariadne.CompareLowPositive

/-! # Lifting all arrows in Theorem 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open HomologicalComplex
variable (F : C ⟶ D) (h₀ : IsIso (homologyMap F 0))
  (h₁ : IsIso (homologyMap F 1)) (h₂ : Mono (homologyMap F 2))

include h₀ in
/-- If two lifts agree in the target, their difference is a closed
label killed by the map in degree zero. -/
theorem faithful {a b : Object C δ} (f g : a ⟶ b)
    (e : (compare F δ).map f = (compare F δ).map g) : f = g := by
  have d : C.d 0 1 f.label = C.d 0 1 g.label :=
    add_left_cancel (f.target.symm.trans g.target)
  let z : Cocycles C 0 := ⟨f.label - g.label, by
    change C.d 0 1 (f.label - g.label) = 0
    rw [map_sub, d, sub_self]⟩
  have ez : onCycles F 0 z = 0 := by
    apply Subtype.ext
    change F.f 0 (f.label - g.label) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Move.label e)
  have hz : z = 0 := ((zero_iff F).mp h₀).1 (ez.trans (map_zero _).symm)
  exact Move.ext (sub_eq_zero.mp (congrArg Subtype.val hz))

include h₀ h₁ in
/-- A target arrow first gives an exact difference in the source.
Correcting a preimage by a closed label then lifts that very arrow. -/
theorem full (a b : Object C δ) (g : (compare F δ).obj a ⟶ (compare F δ).obj b) :
    ∃ f : a ⟶ b, (compare F δ).map f = g := by
  let z : Cocycles C 1 := ⟨b.value - a.value, by
    change C.d 1 2 (b.value - a.value) = 0
    rw [map_sub, a.law, b.law, sub_self]⟩
  have he : D.d 0 1 g.label = F.f 1 z.val := by
    change _ = F.f 1 (b.value - a.value)
    rw [map_sub]
    have e : F.f 1 b.value = F.f 1 a.value + D.d 0 1 g.label := g.target
    rw [e, add_sub_cancel_left]
  obtain ⟨v,hv⟩ := (injective_iff F 0).mp ((iso_iff 1 (homologyMap F 1)).mp h₁).1
    z ⟨g.label,he⟩
  let w : Cocycles D 0 := ⟨g.label - F.f 0 v, by
    change D.d 0 1 (g.label - F.f 0 v) = 0
    rw [map_sub, square, hv, he, sub_self]⟩
  obtain ⟨c,hc⟩ := ((zero_iff F).mp h₀).2 w
  have ec : F.f 0 c.val = g.label - F.f 0 v := congrArg Subtype.val hc
  refine ⟨⟨v + c.val, ?_⟩, Move.ext ?_⟩
  · rw [map_add, show C.d 0 1 c.val = 0 from c.property, add_zero, hv]
    exact (add_sub_cancel _ _).symm
  · change F.f 0 (v + c.val) = g.label
    rw [map_add, ec, add_sub_cancel]

end SHIGURE.Ariadne.Recovery
