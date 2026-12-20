import Formal.SHIGURE.Part5.Numbering.NumberComponent
import Formal.SHIGURE.Part5.Numbering.NumberStabilizer
import Formal.SHIGURE.Part5.Numbering.NumberTorsor

/-!
# 命題D.9・定理16.32　番号付けの連結成分上の作用と自己積の分解

## Implementation notes

成分を保つ置換を開埋込みへの持ち上げでスキームの自己同型に制限する。
台空間上の置換だけでは幾何点に付随する剰余体の写像を区別できないので、
幾何ファイバーの点を射として比較し、番号付け全体での単純推移性を成分に移す。
連結基底上での有限 étale 性により、この一つのファイバーの検査でグラフ分解を得る。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (w : Fiber x (forget q n)) [ConnectedSpace U] (γ : stabilizer q n x w)

local notation "W₀" => component x (forget q n) w
local notation "p₀" => componentMap x (forget q n) w
local notation "j₀" => includePoint x (forget q n) w

/-- 命題D.9 の安定化群の定義から、並べ替えは選んだ開閉成分に値を取る。 -/
private theorem range_deck :
    Set.range ((W₀).ι ≫ rename q n γ.val) ⊆ Set.range (W₀).ι := by
  rintro _ ⟨z, rfl⟩
  rw [range_component]
  change (W₀).ι z ∈ rename q n γ.val ⁻¹' connectedComponent (w.val (IsLocalRing.closedPoint Ω))
  rw [(mem_stabilizer_iff_preimage q n x w γ.val).mp γ.property, ← range_component x _ w]
  exact ⟨z, rfl⟩

/-- 命題D.9 の有限 étale な番号付けの選んだ連結成分上で、Γ の元が定める射。 -/
def deck : (W₀).toScheme ⟶ (W₀).toScheme :=
  IsOpenImmersion.lift (W₀).ι _ (range_deck q n x w γ)

/-- 命題D.9 の `deck` を開閉成分の包含を通じて元の並べ替えと比較する。 -/
theorem deck_ι : deck q n x w γ ≫ (W₀).ι = (W₀).ι ≫ rename q n γ.val :=
  IsOpenImmersion.lift_fac _ _ _

/-- 命題D.9 の `deck` は番号付けを忘れる射を保つので、自己積にグラフを持つ。 -/
theorem deck_comp : deck q n x w γ ≫ p₀ = p₀ := by
  rw [componentMap, ← Category.assoc, deck_ι, Category.assoc, rename_forget]

/-- 命題D.9 の連結成分への制限は番号付けの右作用の単位元を保つ。 -/
theorem deck_one : deck q n x w 1 = 𝟙 (W₀).toScheme := by
  apply (cancel_mono (W₀).ι).mp
  rw [deck_ι, Subgroup.coe_one, rename_one, Category.comp_id, Category.id_comp]

/-- 命題D.9 の連結成分への制限は番号付けの右作用の積の法則を保つ。 -/
theorem deck_mul (δ : stabilizer q n x w) :
    deck q n x w (γ * δ) = deck q n x w γ ≫ deck q n x w δ := by
  apply (cancel_mono (W₀).ι).mp
  rw [deck_ι, Category.assoc, deck_ι, ← Category.assoc, deck_ι, Category.assoc,
    Subgroup.coe_mul, rename_mul]

/-- 命題D.9 の安定化群における逆元が `deck` の逆射を与える。 -/
instance deck_isIso : IsIso (deck q n x w γ) :=
  ⟨⟨deck q n x w γ⁻¹, by rw [← deck_mul, mul_inv_cancel, deck_one],
    by rw [← deck_mul, inv_mul_cancel, deck_one]⟩⟩

/-- 命題D.9 の `deck` の幾何点上の作用を包含射で番号付け全体の右作用に移す。 -/
theorem includePoint_deck (y : Fiber x p₀) :
    j₀ (push x p₀ (deck q n x w γ) (deck_comp q n x w γ) y) =
      act q n x (j₀ y) γ.val := by
  apply Subtype.ext
  change (y.val ≫ deck q n x w γ) ≫ (W₀).ι = (y.val ≫ (W₀).ι) ≫ rename q n γ.val
  rw [Category.assoc, deck_ι, Category.assoc]

/-- 命題D.9 の Γ への所属は、選んだ成分内の任意の番号付けの移動先から判定できる。 -/
theorem mem_stabilizer_iff_act (y : Fiber x p₀) (σ : Equiv.Perm (Fin n)) :
    σ ∈ stabilizer q n x w ↔ act q n x (j₀ y) σ ∈ Set.range j₀ := by
  have hy := connectedComponent_eq
    ((mem_range_includePoint x (forget q n) w (j₀ y)).mp ⟨y, rfl⟩)
  rw [mem_range_includePoint, mem_stabilizer_iff_preimage, hy,
    ← mem_stabilizer_iff_preimage, mem_stabilizer_iff]

variable (e : Fin n ≃ Fiber x q)

include e in
/-- 命題D.9 の根の個数の条件 `e` の下で、成分内の任意の点からの Γ の作用は
基点上で全単射となる。番号付け全体の単純推移性を使う。 -/
theorem deck_bijective (y : Fiber x p₀) :
    Function.Bijective (fun δ : stabilizer q n x w =>
      push x p₀ (deck q n x w δ) (deck_comp q n x w δ) y) := by
  refine ⟨?_, ?_⟩
  · intro δ ε h
    apply Subtype.ext
    apply (shifts q n x e (j₀ y)).injective
    rw [shifts_apply, shifts_apply, ← includePoint_deck, ← includePoint_deck]
    exact congrArg j₀ h
  · intro z
    obtain ⟨σ, hσ⟩ := (shifts q n x e (j₀ y)).surjective (j₀ z)
    rw [shifts_apply] at hσ
    have hs := (mem_stabilizer_iff_act q n x w y σ).mpr ⟨z, hσ.symm⟩
    refine ⟨⟨σ, hs⟩, includePoint_injective x (forget q n) w ?_⟩
    rw [includePoint_deck]
    exact hσ

include e in
/-- 命題D.9 の連結成分の自己積の分解。連結基底、有限 étale 射、幾何基点、
根の個数の条件 `e` により、Γ の作用の開かつ閉なグラフが各点を一度ずつ覆う。 -/
theorem deck_partition [IsAlgClosed Ω] :
    ∀ z : ↥(pullback p₀ p₀), ∃! δ : stabilizer q n x w,
      z ∈ Set.range (graph p₀ p₀ (deck q n x w δ) (deck_comp q n x w δ)) :=
  graph_partition x p₀ p₀ (deck q n x w) (deck_comp q n x w) (deck_bijective q n x w e)

end SHIGURE.Diagnostic.Numbering
