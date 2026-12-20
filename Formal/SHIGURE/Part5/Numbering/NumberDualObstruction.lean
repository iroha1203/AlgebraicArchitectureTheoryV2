import Formal.SHIGURE.Part5.Numbering.NumberDual
import Formal.SHIGURE.Part5.Numbering.NumberValues
import Formal.SHIGURE.Part5.Numbering.NumberSingle
import Formal.SHIGURE.Part5.Geometry.EtaleRootAffine

/-!
# 命題D.9・定理16.32　一根の反例での有限 étale 部分の不存在

## Implementation notes

有限 étale 部分を仮定すると、冪零閉埋め込みによる根の同定がその幾何ファイバーを一点にする。
連結基底上の一点判定から同型を得て、逆射から切断を構成する。この向きだけを使うので
冪零厚みのすべての切断の因数分解を要求しない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat SHIGURE.FiniteRoot
variable (k : Type u) [Field k]

/-- 命題D.9 の有限 étale 部分の切断は根スキームの切断を与える。
基底との可換性だけが必要である。 -/
def extendSection {R Z U : Scheme.{u}} (p : Z ⟶ U) (q : R ⟶ U)
    (i : R ⟶ Z) (hi : i ≫ p = q) (s : Section q) : Section p :=
  ⟨s.val ≫ i, by rw [Category.assoc, hi, s.property]⟩

/-- 命題D.9 の根の選択の合成の値。 -/
theorem extendSection_val {R Z U : Scheme.{u}} (p : Z ⟶ U) (q : R ⟶ U)
    (i : R ⟶ Z) (hi : i ≫ p = q) (s : Section q) :
    (extendSection p q i hi s).val = s.val ≫ i := rfl

open SHIGURE.SmallEtale

/-- 命題D.9 末尾の双対数環の例。幾何点で一根でも、本文の冪零閉埋め込みを持つ
有限 étale スキームは存在しない。 -/
theorem dual_no_etale {R : Scheme.{u}} (q : R ⟶ Spec (.of (DualNumber k)))
    [IsFinite q] [Etale q]
    (i : R ⟶ Spec (.of (AdjoinRoot (radical (DualNumber.eps : DualNumber k)))))
    [IsClosedImmersion i] (hi : i ≫ projection _ = q) : ¬ IsNilpotent i.ker := by
  intro hn
  let U := Spec (.of (DualNumber k))
  haveI : Nonempty U := inferInstanceAs (Nonempty (PrimeSpectrum (DualNumber k)))
  haveI : Subsingleton U := dual_subsingleton k
  haveI : ConnectedSpace U := connectedSpace_iff_univ.mpr
    ⟨Set.univ_nonempty, Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton⟩
  obtain ⟨Ω, _, _, x, _, _⟩ := exists_geometricPoint U (Classical.arbitrary U)
  let b : DualNumber k →+* Ω := atPoint x
  have hb : Spec.map (ofHom b) = x ≫ 𝟙 U := (spec_atPoint x).trans (Category.comp_id x).symm
  let e := rootValues x _ q i hi hn (radical_monic _) (affineSquare _) hb
  have hs : Nat.card (Fiber x q) = 1 := by
    rw [Nat.card_congr e, dual_values k b]
    simp
  obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp hs
  letI : Nonempty (Fiber x q) := ⟨a⟩
  letI : Subsingleton (Fiber x q) := ⟨fun y z => (ha y).trans (ha z).symm⟩
  haveI := isIso_of_singleton x q
  exact (dual_no_section k).false (extendSection _ q i hi ⟨inv q, IsIso.inv_hom_id _⟩)

end SHIGURE.Diagnostic.Numbering
