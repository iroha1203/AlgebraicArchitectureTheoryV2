import Formal.SHIGURE.Part5.Transport.ContextColor
import Formal.SHIGURE.Part5.Transport.ContextTyped

/-!
# 設定14.9(4)　非厳密な二文脈の原始比較

## Implementation notes

縦は恒等、横は一方の文脈でだけ色を統一する。
ビットを変える場合は比較が存在しない。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.TwoColors

/-- ビット上の比較の一意性。 -/
instance paramThin (i : shape.Rule) (x y : data.Parameter i) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton ((show Discrete Bool from x) ⟶ (show Discrete Bool from y)))

/-- 両文脈で縦方向には記録を変えない。 -/
def vertical : Vertical (B := Codiscrete Bool) (R := fun _ => data) (fun _ => rule) where
  step _ := stroke false
  types i := by
    change Bool at i
    cases i <;> exact {
      unit := fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
      comp := fun _ _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
      left_triangle := fun _ _ => Subsingleton.elim _ _
      right_triangle := fun _ _ => Subsingleton.elim _ _
      pentagon := fun _ _ _ _ => Subsingleton.elim _ _ }
  params i := {
    unit := fun _ => Iso.refl _
    comp := fun _ _ => Iso.refl _
    left_triangle := fun _ _ => Subsingleton.elim _ _
    right_triangle := fun _ _ => Subsingleton.elim _ _
    pentagon := fun _ _ _ _ => Subsingleton.elim _ _ }

/-- 一つの記録の二つの塗り方の比較。 -/
def colors (a b : Bool) (x : data.Data true) :
    (paint a).onData true x ≅ (paint b).onData true x where
  hom := (shift _ _,𝟙 (show Entry from x).2)
  inv := (shift _ _,𝟙 (show Entry from x).2)
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- 非恒等の底の射で異なる塗り方を比較する。 -/
def grid : Grid vertical vertical where
  across a := stroke a.as
  types i := by
    change Bool at i
    cases i
    · exact {
        η := fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
        one := fun _ _ => Subsingleton.elim _ _
        two := fun _ _ _ => Subsingleton.elim _ _ }
    · exact {
        η := fun {a b} _ => NatIso.ofComponents (colors b.as a.as) (fun _ => Subsingleton.elim _ _)
        one := fun _ _ => Subsingleton.elim _ _
        two := fun _ _ _ => Subsingleton.elim _ _ }
  params _ := {
    η := fun _ => Iso.refl _
    one := fun _ _ => Subsingleton.elim _ _
    two := fun _ _ _ => Subsingleton.elim _ _ }

/-- 色もビットも偽の記録。 -/
def blank : data.Data true := ((⟨⟨false⟩⟩ : Color),Discrete.mk false)

/-- 厳密な可換式にはできず、ビットを変えると同型による比較もできない。 -/
theorem obstruction :
    ¬ Typed (paint false) (paint true) (paint false) (paint false) ∧
    ¬ Nonempty (blank ≅ (show data.Data true from ((⟨⟨true⟩⟩ : Color),Discrete.mk true))) :=
  ⟨fun e => Bool.false_ne_true (congrArg (fun x : Entry => x.1.of.as) (e.data true blank)).symm,
    fun ⟨e⟩ => Bool.false_ne_true (Discrete.eq_of_hom e.hom.2)⟩

end SHIGURE.Transport.Solution.TwoColors
