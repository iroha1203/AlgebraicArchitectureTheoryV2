import Formal.SHIGURE.Part5.Numbering.NumberDetect
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# 命題D.9・定理16.32　有限 étale スキームのグラフによる分割

## Implementation notes

番号付け上での根の分裂と、重なり上での置換の一意性を同じグラフ分割で扱う。
グラフは相対積への射として作る。二つの射影先の台空間の点だけからは、
相対積の点や幾何点の射は決まらない。そこで開埋込みへの持ち上げにより
グラフへの所属を射の等式に移し、幾何基点上での分割を全体に広げる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U W R : Scheme.{u}} {Ω : Type u} [Field Ω]

section Graph

variable (p : W ⟶ U) (q : R ⟶ U) (a : W ⟶ R) (ha : a ≫ q = p)

/-- 命題D.9 の番号ごとの根や置換を表すグラフ。条件 `ha` は基底との可換性。 -/
def graph : W ⟶ pullback p q :=
  pullback.lift (𝟙 W) a (by rw [Category.id_comp, ha])

/-- 命題D.9 のグラフは、基底との可換性から得られる第一射影の切断。 -/
theorem graph_fst : graph p q a ha ≫ pullback.fst p q = 𝟙 W :=
  pullback.lift_fst _ _ _

/-- 命題D.9 のグラフの第二射影は指定した基底上の射を復元する。 -/
theorem graph_snd : graph p q a ha ≫ pullback.snd p q = a :=
  pullback.lift_snd _ _ _

/-- 命題D.9 のグラフは étale な第一射影の切断なので開埋込みとなる。 -/
instance graph_open [Etale q] : IsOpenImmersion (graph p q a ha) := by
  haveI : Mono (graph p q a ha) := mono_of_mono_fac (graph_fst p q a ha)
  haveI : Etale (graph p q a ha ≫ pullback.fst p q) := by
    rw [graph_fst]
    infer_instance
  haveI := Etale.of_comp (graph p q a ha) (pullback.fst p q)
  exact IsOpenImmersion.of_flat_of_mono _

/-- 命題D.9 の有限性から従う分離性により、第一射影の切断は閉埋込みとなる。 -/
instance graph_closed [IsSeparated q] : IsClosedImmersion (graph p q a ha) := by
  haveI : IsClosedImmersion (graph p q a ha ≫ pullback.fst p q) := by
    rw [graph_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst p q)

/-- 命題D.9 のグラフへの所属判定。étale 性による開埋込みと、
体のスペクトルが一点であることから、第二射影の射としての等号を得る。 -/
theorem point_mem_graph_iff [Etale q] (z : Spec (.of Ω) ⟶ pullback p q) :
    z (IsLocalRing.closedPoint Ω) ∈ Set.range (graph p q a ha) ↔
      (z ≫ pullback.fst p q) ≫ a = z ≫ pullback.snd p q := by
  constructor
  · intro hz
    have hs : Set.range z ⊆ Set.range (graph p q a ha) := by
      rintro _ ⟨t, rfl⟩
      rwa [Subsingleton.elim t (IsLocalRing.closedPoint Ω)]
    rw [← IsOpenImmersion.lift_fac (graph p q a ha) z hs,
      Category.assoc _ _ (pullback.fst p q), graph_fst,
      Category.comp_id, Category.assoc, graph_snd]
  · intro hz
    have he : (z ≫ pullback.fst p q) ≫ graph p q a ha = z := by
      apply pullback.hom_ext
      · rw [Category.assoc, graph_fst, Category.comp_id]
      · rw [Category.assoc, graph_snd, hz]
    exact ⟨(z ≫ pullback.fst p q) (IsLocalRing.closedPoint Ω),
      congrArg (fun f : Spec (.of Ω) ⟶ pullback p q => f (IsLocalRing.closedPoint Ω)) he⟩

end Graph

variable [IsAlgClosed Ω] [ConnectedSpace U] (x : Spec (.of Ω) ⟶ U) {I : Type*} [Finite I]

/-- 命題D.9 の開閉分割の検出。連結基底上の有限 étale 射について、
有限個の開閉部分が幾何基点上で与える分割を全体へ移す。 -/
theorem clopen_partition (q : R ⟶ U) [IsFinite q] [Etale q] (D : I → Set R)
    (h : ∀ i, IsClopen (D i))
    (e : ∀ y : Fiber x q, ∃! i, y.val (IsLocalRing.closedPoint Ω) ∈ D i) :
    ∀ z : R, ∃! i, z ∈ D i := by
  have hu := clopen_univ x q (isClopen_iUnion_of_finite h)
    (fun y => Set.mem_iUnion.mpr (e y).exists)
  intro z
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hu z)
  refine ⟨i, hi, fun j hj => ?_⟩
  obtain ⟨y, hy⟩ := exists_mem_clopen x q ((h j).inter (h i)) ⟨z, hj, hi⟩
  exact (e y).unique hy.1 hy.2

/-- 命題D.9 のグラフ分割。本文の連結基底上の有限 étale 射を扱い、
`h` は根または置換の基底との可換性、`he` は幾何基点上でそれぞれの根または
番号付けが一度ずつ現れる条件。空の添字集合でも成立する。 -/
theorem graph_partition (p : W ⟶ U) (q : R ⟶ U) [IsFinite p] [Etale p] [IsFinite q] [Etale q]
    (s : I → (W ⟶ R)) (h : ∀ i, s i ≫ q = p)
    (he : ∀ w : Fiber x p, Function.Bijective (fun i => push x p (s i) (h i) w)) :
    ∀ z : ↥(pullback p q), ∃! i, z ∈ Set.range (graph p q (s i) (h i)) := by
  apply clopen_partition x (pullback.fst p q ≫ p) (fun i => Set.range (graph p q (s i) (h i)))
  · exact fun i => ⟨(graph p q (s i) (h i)).isClosedEmbedding.isClosed_range,
      IsOpenImmersion.isOpen_range _⟩
  intro y
  let w : Fiber x p := ⟨y.val ≫ pullback.fst p q, by rw [Category.assoc, y.property]⟩
  let r : Fiber x q := ⟨y.val ≫ pullback.snd p q, by
    rw [Category.assoc, ← pullback.condition, y.property]⟩
  obtain ⟨i, hi, hu⟩ := (he w).existsUnique r
  refine ⟨i, (point_mem_graph_iff _ _ _ _ _).mpr (congrArg Subtype.val hi), fun j hj => ?_⟩
  exact hu j (Subtype.ext ((point_mem_graph_iff _ _ _ _ _).mp hj))

end SHIGURE.Diagnostic.Numbering
