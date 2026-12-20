import Formal.SHIGURE.Part5.Numbering.NumberPoint
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Topology.Connected.Clopen

/-!
# 命題D.9・定理16.32　有限 étale スキームへの二射の一致

## Implementation notes

番号付けの積の二座標が一致する部分を、相対対角の像の逆像で定める。
台空間での二つの値の一致だけでは剰余体への写像の違いを検出できない。
対角が開埋込みであることから、任意の試験スキームについて射の等号を復元する。
有限性は対角の像の閉性にだけ使う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {X Y U T : Scheme.{u}} {Ω : Type u} [Field Ω]
  (g : Y ⟶ U) (a b : X ⟶ Y) (h : a ≫ g = b ≫ g)

/-- 命題D.9 の番号付けで除く一致集合。条件 `h` は二座標が同じ基底上にあることを表す。 -/
def eqLocus : Set X :=
  (pullback.lift a b h) ⁻¹' Set.range (pullback.diagonal g)

/-- 命題D.9 の有限 étale 性から、二座標の一致集合は開かつ閉となる。 -/
theorem isClopen_eqLocus [IsFinite g] [Etale g] : IsClopen (eqLocus g a b h) := by
  have hd : IsClopen (Set.range (pullback.diagonal g)) :=
    ⟨(pullback.diagonal g).isClosedEmbedding.isClosed_range, IsOpenImmersion.isOpen_range _⟩
  exact hd.preimage (pullback.lift a b h).continuous

/-- 命題D.9 の一致集合の判定。étale 性による対角への持ち上げを試験射 `r` に適用する。 -/
theorem range_subset_eqLocus_iff [Etale g] (r : T ⟶ X) :
    Set.range r ⊆ eqLocus g a b h ↔ r ≫ a = r ≫ b := by
  constructor
  · intro hr
    have hd : Set.range (r ≫ pullback.lift a b h) ⊆ Set.range (pullback.diagonal g) := by
      rintro _ ⟨t, rfl⟩
      exact hr ⟨t, rfl⟩
    have hf := IsOpenImmersion.lift_fac (pullback.diagonal g) _ hd
    calc
      r ≫ a = (r ≫ pullback.lift a b h) ≫ pullback.fst g g := by
        rw [Category.assoc, pullback.lift_fst]
      _ = (r ≫ pullback.lift a b h) ≫ pullback.snd g g := by
        rw [← hf, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
      _ = r ≫ b := by rw [Category.assoc, pullback.lift_snd]
  · intro hr
    have hf : (r ≫ a) ≫ pullback.diagonal g = r ≫ pullback.lift a b h := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc,
          pullback.lift_fst]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc,
          pullback.lift_snd, hr]
    rintro _ ⟨t, rfl⟩
    exact ⟨(r ≫ a) t, congrArg (fun f : T ⟶ pullback g g => f t) hf⟩

/-- 命題D.9 の幾何点での一致判定。étale 性と体のスペクトルが一点であることを使う。 -/
theorem point_mem_eqLocus_iff [Etale g] (z : Spec (.of Ω) ⟶ X) :
    z (IsLocalRing.closedPoint Ω) ∈ eqLocus g a b h ↔ z ≫ a = z ≫ b := by
  rw [← range_subset_eqLocus_iff g a b h z]
  constructor
  · intro hz
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t (IsLocalRing.closedPoint Ω)]
  · exact fun hz => hz ⟨_, rfl⟩

include h in
/-- 命題D.9 の連結成分上での根の一意性。有限 étale な標的への二射は、
成分上で選んだ幾何基点 `z` で一致すれば全域で一致する。 -/
theorem eq_of_point_eq [IsFinite g] [Etale g] [PreconnectedSpace X]
    (z : Spec (.of Ω) ⟶ X) (hz : z ≫ a = z ≫ b) : a = b := by
  have hu := (isClopen_eqLocus g a b h).eq_univ
    ⟨_, (point_mem_eqLocus_iff g a b h z).mpr hz⟩
  have he := (range_subset_eqLocus_iff g a b h (𝟙 X)).mp (by rw [hu]; exact Set.subset_univ _)
  simpa only [Category.id_comp] using he

/-- 命題D.9 の固定点対応の単射性。連結基底と有限 étale 性を基底上の二切断に使う。 -/
theorem evaluate_injective [PreconnectedSpace U] (x : Spec (.of Ω) ⟶ U)
    (q : Y ⟶ U) [IsFinite q] [Etale q] : Function.Injective (evaluate x q) := by
  intro s t hst
  exact Subtype.ext (eq_of_point_eq q s.val t.val (s.property.trans t.property.symm) x
    (congrArg Subtype.val hst))

end SHIGURE.Diagnostic.Numbering
