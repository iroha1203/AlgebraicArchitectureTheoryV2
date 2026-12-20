import Formal.SHIGURE.Part5.Numbering.NumberDetect
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# 命題D.9・定理16.32　一点の幾何ファイバーによる同型判定

## Implementation notes

固定された根の像から切断を復元するため、有限 étale 射の相対対角に
`clopen_univ` を適用する。台空間の点の単射性だけでは剰余体の写像を
区別できないので、二つの幾何点の射としての一致から対角への分解を得る。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ U) (q : R ⟶ U) [IsFinite q] [Etale q] [ConnectedSpace U]

/-- 命題D.9 の連結基底上の有限 étale 射に対する単射判定。
幾何基点上に高々一点しかないという条件は、固定された根の像に適用する。 -/
theorem mono_of_subsingleton [Subsingleton (Fiber x q)] : Mono q := by
  apply (pullback.isIso_diagonal_iff q).mp
  refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨?_⟩⟩
  have hd : IsClopen (Set.range (pullback.diagonal q)) :=
    ⟨(pullback.diagonal q).isClosedEmbedding.isClosed_range, IsOpenImmersion.isOpen_range _⟩
  apply Set.range_eq_univ.mp
  apply clopen_univ x (pullback.fst q q ≫ q) hd
  intro y
  let a : Fiber x q := ⟨y.val ≫ pullback.fst q q, by rw [Category.assoc, y.property]⟩
  let b : Fiber x q := ⟨y.val ≫ pullback.snd q q, by
    rw [Category.assoc, ← pullback.condition, y.property]⟩
  have he : a.val ≫ pullback.diagonal q = y.val := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Subsingleton.elim a b, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  exact ⟨a.val (IsLocalRing.closedPoint Ω),
    congrArg (fun f : Spec (.of Ω) ⟶ pullback q q => f (IsLocalRing.closedPoint Ω)) he⟩

/-- 命題D.9 の固定点から切断を作る同型判定。連結性と有限 étale 性は本文の仮定。
幾何基点上の存在と一意性は選んだ固定点とその軌道が一点であることに対応する。 -/
theorem isIso_of_singleton [Subsingleton (Fiber x q)] [Nonempty (Fiber x q)] : IsIso q := by
  haveI := mono_of_subsingleton x q
  haveI : Surjective q := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (Fiber x q))
    have h := image_nonempty_clopen q isClopen_univ ⟨y.val (IsLocalRing.closedPoint Ω), trivial⟩
    rw [Set.image_univ] at h
    exact ⟨Set.range_eq_univ.mp h⟩
  exact Flat.isIso_of_surjective_of_mono q

end SHIGURE.Diagnostic.Numbering
