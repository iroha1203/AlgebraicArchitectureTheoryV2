import Formal.SHIGURE.Part5.Numbering.NumberPoint

/-!
# 命題D.9・定理16.32　有限射の像からの幾何点の持ち上げ

## Implementation notes

剰余体拡大を選んで埋め込む代わりに、幾何点での引き戻しで指定した点の上にある
点を取り、代数閉体上の閉点との対応により同じ基点上の射に戻す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ U) (q : R ⟶ U) [IsFinite q]

/-- 命題D.9 の有限射の像の指定点まで、固定した幾何点を持ち上げる。 -/
theorem lift_point (z : R) (hz : q z = x (IsLocalRing.closedPoint Ω)) :
    ∃ y : Fiber x q, y.val (IsLocalRing.closedPoint Ω) = z := by
  obtain ⟨t, _, ht⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := x) (g := q) (IsLocalRing.closedPoint Ω) z hz.symm
  obtain ⟨y, rfl⟩ := (points x q).surjective t
  exact ⟨y, (points_snd x q y).symm.trans ht⟩

/-- 命題D.9 の有限射の像に幾何点の台が入ることと、その上の根の存在は同値。 -/
theorem nonempty_iff :
    Nonempty (Fiber x q) ↔ x (IsLocalRing.closedPoint Ω) ∈ Set.range q := by
  constructor
  · rintro ⟨y⟩
    exact ⟨_, congrArg (fun g : Spec (.of Ω) ⟶ U => g (IsLocalRing.closedPoint Ω)) y.property⟩
  · rintro ⟨z, hz⟩
    exact ⟨(lift_point x q z hz).choose⟩

/-- 命題D.9 の有限全射は各幾何基点の上に点を持つ。 -/
theorem nonempty_of_surjective [Surjective q] : Nonempty (Fiber x q) :=
  (nonempty_iff x q).mpr (q.surjective _)

end SHIGURE.Diagnostic.Numbering
