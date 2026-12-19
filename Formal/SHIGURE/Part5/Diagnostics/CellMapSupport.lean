import Formal.SHIGURE.Part5.Diagnostics.CellMap
import Formal.SHIGURE.Part5.Diagnostics.Visible

/-!
# 命題16.2　交差生成と支持制限

## Implementation notes

頂点条件からの導出には粗側の交差生成だけが必要である。細側では下位セルへの単調性を用い、制限は両側の支持と指定集合の交差で扱う。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic

variable {K M N : Cells.{u}} {T : Type v} {U : Type w}

namespace CellMap

variable {m : CellMap K M} {ρ : T → U} {A : Support K T} {B : Support M U}

/-- 命題16.2 の頂点から辺への支持条件。細側の端点への包含と辺の整合性を使う。 -/
theorem Compatible.maps_edge (h : m.Compatible) (ha : A.FaceMono) (b : M.V → Set U)
    (hv : ∀ v, Set.MapsTo ρ (A.v v) (b (m.v v)))
    (e : K.E) (z : M.E) (he : m.e e = some z) :
    Set.MapsTo ρ (A.e e) ((Support.generated M b).e z) := by
  obtain ⟨hs,ht⟩ := h.edge e z he
  rw [Support.generated_e, ← hs, ← ht]
  exact fun _ hx => ⟨hv _ (ha.src e hx), hv _ (ha.tgt e hx)⟩

/-- 命題16.2 の交差生成の場合の支持条件。三辺の整合性から面でも導く。 -/
theorem Compatible.maps_generated (h : m.Compatible) (ha : A.FaceMono) (b : M.V → Set U)
    (hv : ∀ v, Set.MapsTo ρ (A.v v) (b (m.v v))) :
    m.MapsSupport ρ A (Support.generated M b) where
  vertex := hv
  edge := h.maps_edge ha b hv
  face f z hf := by
    obtain ⟨h₁,h₂,h₃⟩ := h.face f z hf
    rw [Support.generated_f]
    have he := h.maps_edge ha b hv
    exact fun _ hx => ⟨⟨he _ _ h₁ (ha.first f hx), he _ _ h₂ (ha.middle f hx)⟩,
      he _ _ h₃ (ha.last f hx)⟩

/-- 命題16.2 の両側が交差生成の場合は頂点での検査だけでよい。 -/
theorem Compatible.generated_iff (h : m.Compatible) (a : K.V → Set T) (b : M.V → Set U) :
    m.MapsSupport ρ (Support.generated K a) (Support.generated M b) ↔
      ∀ v, Set.MapsTo ρ (a v) (b (m.v v)) :=
  ⟨fun H => H.vertex, h.maps_generated (Support.generated_mono a) b⟩

/-- 命題16.2 の一般の支持制限。細側の集合を粗側の指定集合へ送ることだけを仮定する。 -/
theorem MapsSupport.restrict (hs : m.MapsSupport ρ A B)
    {L : Set T} {R : Set U} (h : Set.MapsTo ρ L R) :
    m.MapsSupport ρ (A.restrict L) (B.restrict R) where
  vertex v _ hx := ⟨hs.vertex v hx.1, h hx.2⟩
  edge e z he _ hx := ⟨hs.edge e z he hx.1, h hx.2⟩
  face f z hf _ hx := ⟨hs.face f z hf hx.1, h hx.2⟩

end CellMap

end SHIGURE.Diagnostic
