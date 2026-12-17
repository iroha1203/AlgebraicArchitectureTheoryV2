import Formal.SHIGURE.Part4.Ariadne.NetworkDualData

/-! # Both always allowed columns in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (reflect : Bool) (x y : F)
local notation "R" => ops reflect x y
local notation "T" => selection R R
local notation "σ" => scalar R R

/-- Before authorizing either candidate the two remaining coordinates
are u and h. -/
abbrev Core := Demand.scope F design T ∅

/-- Insert the two named components in the true domain of D. -/
def fromPair (a : F × F) : Core reflect x y := by
  let w := values a.1 a.2 0 0
  refine ⟨⟨fun e => (line R R e.2.1).symm (w e), ?_⟩, ?_⟩
  · funext e
    change (line R R e.val.2.1).symm (values a.1 a.2 0 0 e.val) = 0
    rw [values_fixed _ _ _ _ e.val e.property, map_zero]
  · intro d hd
    change (line R R d.val.2.1).symm (values a.1 a.2 0 0 d.val) = 0
    rw [(forbidden ∅ a.1 a.2 0 0).mpr ⟨fun _ => rfl,fun _ => rfl⟩ d hd, map_zero]

/-- Candidate values vanish by the defining support condition. -/
theorem no_candidate (a : Core reflect x y) :
    entryAt reflect x y a.val .b = 0 ∧ entryAt reflect x y a.val .c = 0 :=
  ⟨(congrArg (line R R p) (a.property b (by simp))).trans (map_zero _),
   (congrArg (line R R p) (a.property c (by simp))).trans (map_zero _)⟩

/-- Compute D for every element of its original domain. -/
theorem core_matrix (a : Core reflect x y) :
    let s := entryAt reflect x y a.val
    facesLine reflect x y (Demand.D F design T σ a) =
      (s .e, if reflect then s .e else s .e + 2 * s .a) := by
  intro s
  change facesLine reflect x y (Space.globalD1 F σ design.P a.val) = _
  rw [full_matrix]
  simp only [(no_candidate reflect x y a).1, (no_candidate reflect x y a).2, add_zero, sub_zero]
  rfl

/-- Every pair of coordinates occurs in the preceding formula. -/
theorem core_pair (u h : F) :
    facesLine reflect x y (Demand.D F design T σ (fromPair reflect x y (u,h))) =
      (u, if reflect then u else u + 2 * h) := by
  rw [core_matrix]
  change ((line R R p) ((line R R p).symm u),
    if reflect then (line R R p) ((line R R p).symm u)
    else (line R R p) ((line R R p).symm u) + 2 * (line R R p) ((line R R p).symm h)) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end SHIGURE.Ariadne.Network
