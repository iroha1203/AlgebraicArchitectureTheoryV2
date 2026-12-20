import Formal.SHIGURE.Part5.Geometry.ScalarStalk
import Formal.SHIGURE.Part5.Geometry.ScalarStratum
import Formal.SHIGURE.Part5.Geometry.ScalarPartition
import Formal.SHIGURE.Part5.Diagnostics.DefectFinite

/-!
# 定理16.9　同値分割の局所閉部分スキーム上でのコホモロジー次元

## Implementation notes

アフィンチャートの二つの点が同じ部分スキームを経由する場合と、部分スキームに
移した読み出しをその上の二点で評価する場合を扱う。茎を定義16.1 の複体に移し、
各式の実現値を同じ Source で対応させる。これにより二つの剰余体の間に写像を選ばず、
共通の診断係数環上で微分を保つ同型を得る。体係数の場合は定理16.3 から茎の
コホモロジーの有限次元性も移し、各次数の次元を比較する。
-/

open CategoryTheory AlgebraicGeometry CommRingCat SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily
open Scalar

variable {A Ω Ω' : Type u} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  [Field Ω'] [IsAlgClosed Ω'] {S L : Type u} [Finite S] [Finite L] {K : Cells.{u}}
  (a : L → S → A) (Λ : Type u) (U : Support K S) (h : U.FaceMono)
  (x : Spec (.of Ω) ⟶ Spec (.of A)) (y : Spec (.of Ω') ⟶ Spec (.of A))

/-- 定理16.9 の茎。構成16.8 のアフィンチャート上の診断複体に幾何点の茎関手を施す。 -/
abbrev scalarFiber [CommRing Λ] :=
  ((point x).sheafFiber.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (scalarComplex (𝟙 (Spec (.of A))) a Λ U h)

/-- 定理16.9 の茎の表示。幾何点の係数準同型は補題D.1 の `atPoint` で復元する。 -/
def scalarFiberIso [CommRing Λ] :
    scalarFiber a Λ U h x ≅ (input (evalAt a (atPoint x)) U h).complex Λ :=
  scalarStalkIso (𝟙 _) a Λ x U h (atPoint x) ((spec_atPoint x).trans (Category.comp_id x).symm)

/-- 定理16.9 の任意の幾何点における有限次元性。構成16.8 の有限入力と体係数に
定理16.3 の `Input.finite_H` を適用する。 -/
theorem finiteDimensional_scalarFiber_homology [Field Λ] (n : ℤ) :
    FiniteDimensional Λ ((scalarFiber a Λ U h x).homology n) := by
  let P := input (evalAt a (atPoint x)) U h
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u+1} Λ) (ComplexShape.up ℤ) n
  haveI : FiniteDimensional Λ (H.obj (P.complex Λ)) := P.finite_H Λ n
  exact (H.mapIso (scalarFiberIso a Λ U h x).symm).toLinearEquiv.finiteDimensional

/-- 定理16.9 の同値分割が一致する二点で使う茎の比較。分割の一致により
`partitionIso` が適用でき、診断係数には任意の可換環を取れる。 -/
def scalarFiberIsoOfPartition [CommRing Λ]
    (e : ∀ l i j, atPoint x (a l i) = atPoint x (a l j) ↔
      atPoint y (a l i) = atPoint y (a l j)) :
    scalarFiber a Λ U h x ≅ scalarFiber a Λ U h y :=
  scalarFiberIso a Λ U h x ≪≫
    partitionIso (evalAt a (atPoint x)) (evalAt a (atPoint y))
      (fun l i j => ⟨fun eq => ULift.ext _ _ ((e l i j).mp (congrArg ULift.down eq)),
        fun eq => ULift.ext _ _ ((e l i j).mpr (congrArg ULift.down eq))⟩) U h Λ ≪≫
    (scalarFiberIso a Λ U h y).symm

variable (r : L → Setoid S)

omit [IsAlgClosed Ω] in
/-- 定理16.9 の部分スキームを経由する体値点の等号判定。局所閉埋込みがモノ射であるため
経由の一意性は `isImmersion_stratumInclusion` から得られる。 -/
theorem atPoint_eq_iff_of_stratum
    (hx : ∃ p : Spec (.of Ω) ⟶ Spec (.of (StratumRing a r)), p ≫ stratumInclusion a r = x) :
    ∀ l i j, atPoint x (a l i) = atPoint x (a l j) ↔ (r l).r i j := by
  haveI := isImmersion_stratumInclusion a r
  obtain ⟨p, hp⟩ := hx
  exact (existsUnique_stratumInclusion_iff a r x).mp
    ⟨p, hp, fun q hq => (cancel_mono (stratumInclusion a r)).mp (hq.trans hp.symm)⟩

section Ambient
variable (hx : ∃ p : Spec (.of Ω) ⟶ Spec (.of (StratumRing a r)), p ≫ stratumInclusion a r = x)
  (hy : ∃ q : Spec (.of Ω') ⟶ Spec (.of (StratumRing a r)), q ≫ stratumInclusion a r = y)

/-- 定理16.9 のアフィンチャート上の茎の比較。両幾何点が同じ局所閉部分スキームを
経由するとき、各読み出しの等号判定を通じて定義16.1 の複体を同一視する。 -/
def scalarFiberIsoOfStratum [CommRing Λ] : scalarFiber a Λ U h x ≅ scalarFiber a Λ U h y :=
  scalarFiberIsoOfPartition a Λ U h x y fun l i j =>
    (atPoint_eq_iff_of_stratum a x r hx l i j).trans (atPoint_eq_iff_of_stratum a y r hy l i j).symm

include hx hy in
/-- 定理16.9 のアフィンチャートでの一定次元性。体係数を固定し、同じ分割の部分スキームを
経由する二点で、`finiteDimensional_scalarFiber_homology` の有限次元空間を比較する。 -/
theorem finrank_scalarFiber_eq_of_stratum [Field Λ] (n : ℤ) :
    Module.finrank Λ ((scalarFiber a Λ U h x).homology n) =
      Module.finrank Λ ((scalarFiber a Λ U h y).homology n) :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (scalarFiberIsoOfStratum a Λ U h x y r hx hy)).toLinearEquiv.finrank_eq

end Ambient

variable (p : Spec (.of Ω) ⟶ Spec (.of (StratumRing a r)))
  (q : Spec (.of Ω') ⟶ Spec (.of (StratumRing a r)))

/-- 定理16.9 の部分スキーム上の茎の比較。構成16.8 の読み出しを構造射で移すと、
どの二幾何点でも `stratum_eq_iff` により同値分割が一致する。 -/
def scalarFiberIsoOnStratum [CommRing Λ] :
    scalarFiber (fun l => stratumMap a r ∘ a l) Λ U h p ≅
      scalarFiber (fun l => stratumMap a r ∘ a l) Λ U h q :=
  scalarFiberIsoOfPartition _ Λ U h p q fun l i j =>
    (stratum_eq_iff a r (atPoint p) l i j).trans (stratum_eq_iff a r (atPoint q) l i j).symm

/-- 定理16.9 末尾。指定分割の局所閉部分スキーム上で再構成した診断複体の
体係数コホモロジーは、任意の二幾何点で各次数の次元が等しい。 -/
theorem finrank_scalarFiber_eq_on_stratum [Field Λ] (n : ℤ) :
    Module.finrank Λ ((scalarFiber (fun l => stratumMap a r ∘ a l) Λ U h p).homology n) =
      Module.finrank Λ ((scalarFiber (fun l => stratumMap a r ∘ a l) Λ U h q).homology n) :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (scalarFiberIsoOnStratum a Λ U h r p q)).toLinearEquiv.finrank_eq

end SHIGURE.Diagnostic.RootFamily
