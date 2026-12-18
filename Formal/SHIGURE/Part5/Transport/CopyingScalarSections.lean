import Formal.SHIGURE.Part5.Transport.CopyingScalar
import Formal.SHIGURE.Part3.SemanticChanges.CopyingTheorySemantics

/-!
# 定理14.2　局所分裂表示上の係数変更とスカラー読取

## Implementation notes

元の複製実現を分裂させる被覆を第7章の引き戻しにも用いる。各片のモデルは
独立に取り、片の上の任意のアフィンテストへ制限する。まず層の射の自然性を
用いて、指定入力の像が局所定数な入力の逆像になることを示す。これにより、
切断の値 sort と係数環を同一視せずに定理4.9の比較を適用できる。
-/

open AlgebraicGeometry CategoryTheory Opposite
universe u
noncomputable section
namespace SHIGURE.Transport
open Copying SemanticChanges.CopyingTheory

variable {X : Scheme.{u}} {σ : Signature.{u}} {R R' : Type u} [CommRing R] [CommRing R']

/-- 相対テストの制限は第1章の構造保存射を与える。部分操作には定義域の制限を使う。 -/
def copyingSectionRestriction (A : SheafStructure σ (Scheme.zariskiTopology.over X))
    {U V : Over X} (g : V ⟶ U) : StructureMap (A.sections (op U)) (A.sections (op V)) where
  onSort s := (A.carrier s).val.map g.op
  total_comm f x := (FunctorToTypes.naturality _ _ (A.total f).val g.op x).symm
  relation_mem r _ h := (A.relation r).carrier.map g.op h
  partial_mem p _ h := (A.partialDomain p).carrier.map g.op h
  partial_comm p x := (FunctorToTypes.naturality _ _ (A.partialValue p).val g.op x).symm
  quantity_comm q x := (FunctorToTypes.naturality _ _ (A.quantity q).val g.op x).symm

variable {A : SheafStructure σ (Scheme.zariskiTopology.over X)}
  (N : Structure σ) (φ : A ⟶ constantStructure X N) (q : OrderedEquation σ)

/-- 分裂表示で指定入力を束ねる。各点での評価により前件と両項の定義域が保たれる。 -/
def copyingChartInput (U : Over X) (x : q.jointInputs (A.sections (op U))) :
    LocallyConstant U.left (q.jointInputs N) :=
  let y := q.mapInput (SheafStructure.Hom.sections φ (op U)) x
  let a : LocallyConstant U.left (Assignment N.carrier q.context) :=
    (constantTupleMap X N.carrier q.context).val.app (op U) y.val
  LocallyConstant.desc (g := Subtype.val)
    (fun z => q.mapInput (evaluateConstantSections N U z) y) a rfl Subtype.val_injective

/-- 分裂表示を変数ごとに制限しても、入力の局所定数な切断を制限しても一致する。 -/
theorem copyingChartInput_restrict {U V : Over X} (g : V ⟶ U)
    (x : q.jointInputs (A.sections (op U))) :
    copyingChartInput N φ q V (q.mapInput (copyingSectionRestriction A g) x) =
      (copyingChartInput N φ q U x).comap ⟨g.left, g.left.continuous⟩ := by
  apply LocallyConstant.ext
  intro z
  apply Subtype.ext
  apply Assignment.ext
  intro s v
  exact congrArg (fun a : LocallyConstant V.left (N.carrier s) => a z)
    (FunctorToTypes.naturality _ _ (φ.onSort s).val g.op (x.val.get v))

/-- アフィンテストを環射に沿って引き戻し、第4章の係数変更後の恒等テストから
元のテストへの射を得る。 -/
def copyingAffineTestMap (t : Spec (CommRingCat.of R) ⟶ X) (b : R →+* R') :
    (Over.map t).obj ((Over.map (Spec.map (CommRingCat.ofHom b))).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of R'))))) ⟶ Over.mk t :=
  Over.homMk (Spec.map (CommRingCat.ofHom b)) (by simp)

/-- アフィンテスト t での指定入力の像を、実際に係数変更した層の切断として読み取る。 -/
def copyingAffineInput (t : Spec (CommRingCat.of R) ⟶ X) (b : R →+* R')
    (x : q.jointInputs (A.sections (op (Over.mk t)))) :
    LocallyConstant (Spec (CommRingCat.of R')) (q.jointInputs N) :=
  copyingChartInput (A := changeCopyingCoefficients b (restrictStructure t A)) N
    (restrictStructureMap (Spec.map (CommRingCat.ofHom b)) (restrictStructureMap t φ)) q
    (Over.mk (𝟙 (Spec (CommRingCat.of R'))))
    (q.mapInput (copyingSectionRestriction A (copyingAffineTestMap t b)) x)

/-- 定理14.2の係数変更による指定入力の像は、分裂表示での分割点の逆像に一致する。 -/
theorem copyingAffineInput_eq_comap (t : Spec (CommRingCat.of R) ⟶ X) (b : R →+* R')
    (x : q.jointInputs (A.sections (op (Over.mk t)))) :
    let f := Spec.map (CommRingCat.ofHom b)
    copyingAffineInput N φ q t b x =
      (copyingChartInput N φ q (Over.mk t) x).comap ⟨f, f.continuous⟩ :=
  copyingChartInput_restrict N φ q (copyingAffineTestMap t b) x

variable {S T : Theory.{u}} (i : Interpretation S T)

/-- 定理14.2の複製方式。元の実現の分裂被覆を保ち、各片の値 sort を環として
読む任意の指定等式について、全アフィンテスト上で翻訳と係数変更を比較する。 -/
theorem copyingScalar_local_residual (D : Models T X) (e : OrderedEquation S.signature) :
    ∃ (C : Scheme.OpenCover.{u,u} X) (M : ∀ _j : C.I₀, Model T),
      ∀ j, Nonempty (restrictStructure (C.f j) D.obj ≅ constantStructure (C.X j) (M j).obj) ∧
        ∃ ψ : restrictStructure (C.f j) (structurePullback i D) ≅
            constantStructure (C.X j) (i.pullbackModel (M j)).obj,
          ∀ {K K' : Type u} [CommRing K] [CommRing K']
            [r : CommRing ((M j).obj.carrier (i.onSort e.result))]
            (κ : (M j).obj.carrier (i.onSort e.result) →+* K)
            (t : Spec (CommRingCat.of K) ⟶ C.X j) (b : K →+* K')
            (x : e.jointInputs ((restrictStructure (C.f j) (structurePullback i D)).sections
              (op (Over.mk t)))),
            let N := (i.pullbackModel (M j)).obj
            let a := copyingChartInput N ψ.hom e (Over.mk t) x
            copyingScalar (b.comp κ) (@OrderedEquation.residual _ (translateEquation i e) (M j).obj r)
                ((copyingAffineInput N ψ.hom e t b x).map (translateInput i (M j) e)) =
              b (copyingScalar κ (e.leftValue N) a - copyingScalar κ (e.rightValue N) a) := by
  obtain ⟨C, split⟩ := D.property.1
  choose M charts using split
  refine ⟨C, M, fun j => ⟨charts j, ?_⟩⟩
  obtain ⟨ψ⟩ := split_on_original_cover i D C M charts j
  refine ⟨ψ, ?_⟩
  intro K K' _ _ r κ t b x N a
  rw [copyingAffineInput_eq_comap]
  exact copyingScalar_change_residual i (M j) e κ b a

end SHIGURE.Transport
