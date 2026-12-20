import Formal.SHIGURE.Part5.Numbering.NumberDetect

/-!
# 命題D.9・定理16.32　基点を含む開閉部分スキーム

## Implementation notes

成分を任意の有限 étale 射に対して構成し、幾何点の持ち上げを包含射との合成で特徴付ける。
この形なら番号付けを選び直しても、成分のファイバーの比較に台の点の等号だけを使わずに済む。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R Z : Scheme.{u}} {Ω : Type u} [Field Ω]
  (x : Spec (.of Ω) ⟶ U) (q : R ⟶ U) [IsFinite q] [Etale q] [ConnectedSpace U] (w : Fiber x q)

/-- 命題D.9 の連結基底上で基点を含む成分。開性は有限 étale 性から従う。 -/
def component : R.Opens :=
  ⟨connectedComponent (w.val (IsLocalRing.closedPoint Ω)),
    (isClopen_connectedComponent q _).isOpen⟩

/-- 命題D.9 の成分の像は基点の連結成分である。 -/
theorem range_component : Set.range (component x q w).ι =
    connectedComponent (w.val (IsLocalRing.closedPoint Ω)) := (component x q w).range_ι

/-- 命題D.9 の成分の包含は閉埋込みでもある。 -/
instance closed_component : IsClosedImmersion (component x q w).ι :=
  .of_isPreimmersion _ (by rw [range_component]; exact (isClopen_connectedComponent q _).isClosed)

/-- 命題D.9 の成分の連結性。 -/
instance connected_component : ConnectedSpace (component x q w).toScheme :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

/-- 命題D.9 の成分から基底への有限 étale 射。 -/
abbrev componentMap := (component x q w).ι ≫ q

/-- 命題D.9 の成分は基底を覆う。 -/
instance surjective_component : Surjective (componentMap x q w) := by
  constructor
  apply Set.range_eq_univ.mp
  change Set.range (q ∘ (component x q w).ι) = _
  rw [Set.range_comp, range_component, image_connectedComponent q]

/-- 命題D.9 の成分上の幾何点を元の被覆へ送る。 -/
def includePoint : Fiber x (componentMap x q w) → Fiber x q :=
  push x (componentMap x q w) (component x q w).ι rfl

/-- 命題D.9 の成分への因数分解は開埋込みなので一意。 -/
theorem includePoint_injective : Function.Injective (includePoint x q w) := by
  intro a b h
  exact Subtype.ext ((cancel_mono (component x q w).ι).mp (congrArg Subtype.val h))

/-- 命題D.9 の成分に幾何点が入る条件。体のスペクトルは一点である。 -/
theorem mem_range_includePoint (y : Fiber x q) :
    y ∈ Set.range (includePoint x q w) ↔ y.val (IsLocalRing.closedPoint Ω) ∈
      connectedComponent (w.val (IsLocalRing.closedPoint Ω)) := by
  rw [← range_component x q w]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.val (IsLocalRing.closedPoint Ω), rfl⟩
  · intro h
    have hy : Set.range y.val ⊆ Set.range (component x q w).ι := by
      rintro _ ⟨z, rfl⟩
      rwa [Subsingleton.elim z (IsLocalRing.closedPoint Ω)]
    let a := IsOpenImmersion.lift (component x q w).ι y.val hy
    have ha : a ≫ (component x q w).ι = y.val := IsOpenImmersion.lift_fac _ _ _
    exact ⟨⟨a, by rw [componentMap, ← Category.assoc, ha, y.property]⟩, Subtype.ext ha⟩

/-- 命題D.9 の成分上の指定した幾何基点。 -/
def start : Fiber x (componentMap x q w) :=
  ((mem_range_includePoint x q w w).mpr mem_connectedComponent).choose

/-- 命題D.9 の成分の基点は元の点を持ち上げる。 -/
theorem includePoint_start : includePoint x q w (start x q w) = w :=
  ((mem_range_includePoint x q w w).mpr mem_connectedComponent).choose_spec

end SHIGURE.Diagnostic.Numbering
