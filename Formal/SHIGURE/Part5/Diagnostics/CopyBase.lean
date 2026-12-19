import Formal.SHIGURE.Part5.Diagnostics.DeformDual
import Formal.SHIGURE.Part5.Diagnostics.Visible
import Mathlib.Data.Fintype.Option

/-!
# 例16.23　複製した面と同じ三辺を読む鎖写像

## Implementation notes

面の名前を旧面へ写す関数で三辺を指定する。全体の Option と、可視性を取った後の部分型で同じ鎖写像が使える。辺と頂点には恒等を使い、別々の座標への変換を避ける。
-/

open CategoryTheory HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation
variable {K : Cells.{u}} {X : Type u} [Finite X] {T : Type v}

/-- 例16.23 で指定名ごとに旧面の三辺を使うセル系。 -/
def faces (K : Cells.{u}) {X : Type u} [Finite X] (π : X → K.F) : Cells.{u} where
  V := K.V
  E := K.E
  F := X
  s := K.s
  t := K.t
  e01 x := K.e01 (π x)
  e02 x := K.e02 (π x)
  e12 x := K.e12 (π x)
  v0 x := K.v0 (π x)
  v1 x := K.v1 (π x)
  v2 x := K.v2 (π x)

/-- 例16.23 の各面の三辺は複製元と同じ順序である。 -/
theorem sides (π : X → K.F) (x : X) :
    (faces K π).e01 x = K.e01 (π x) ∧ (faces K π).e02 x = K.e02 (π x) ∧
      (faces K π).e12 x = K.e12 (π x) := ⟨rfl,rfl,rfl⟩

/-- 例16.23 の縮約の一般形。頂点と辺の自由加群は変わらない。 -/
def collapse (K : Cells.{u}) {X : Type u} [Finite X] (π : X → K.F)
    (Λ : Type r) [CommRing Λ] : Chain (faces K π) K Λ where
  v := LinearMap.id
  e := LinearMap.id
  f := lmapDomain Λ Λ π
  comm₁ _ := rfl
  comm₂ := on_basis ((K.boundary2 Λ).comp (lmapDomain Λ Λ π)) ((faces K π).boundary2 Λ)
    fun x => by
      rw [LinearMap.comp_apply,lmapDomain_apply,mapDomain_single,
        Cells.boundary2_single]
      erw [Cells.boundary2_single (faces K π) Λ x]
      rfl

variable (π : X → K.F) (Λ : Type r) [CommRing Λ]

/-- 例16.23 の縮約は二次だけを変更する。 -/
theorem collapse_low :
    (collapse K π Λ).v = LinearMap.id ∧ (collapse K π Λ).e = LinearMap.id :=
  ⟨rfl,rfl⟩

/-- 例16.23 の縮約は指定された旧面に各基底を送る。 -/
theorem collapse_single (x : X) (c : Λ) :
    (collapse K π Λ).f (single x c) = single (π x) c := mapDomain_single

/-- 例16.23 の比較の面座標は名前の関数に沿った引き戻し。 -/
theorem pull_apply (z : K.F → Λ) (x : X) :
    (collapse K π Λ).pull.f 2 z x = z (π x) := by
  change Cells.pull (collapse K π Λ).f z x = _
  rw [Cells.pull_apply,collapse_single]
  simp

/-- 例16.23 の複製。新しい名前 none に指定された面 g の三辺を与える。 -/
abbrev cells (K : Cells.{u}) (g : K.F) := faces K (fun a : Option K.F => a.getD g)

/-- 例16.23 の面複製の支持。 -/
def support (U : Support K T) (g : K.F) : Support (cells K g) T where
  v := U.v
  e := U.e
  f x := U.f (x.getD g)

/-- 例16.23 の面の支持は新旧の二つの名前で等しい。 -/
theorem support_eq (U : Support K T) (g : K.F) :
    (support U g).f none = U.f g ∧ (∀ x, (support U g).f (some x) = U.f x) ∧
      (support U g).v = U.v ∧ (support U g).e = U.e :=
  ⟨rfl,fun _ => rfl,rfl,rfl⟩

/-- 例16.23 で重複する面は同じ三辺と支持を使うため face 単調性を保つ。 -/
theorem mono {U : Support K T} (hu : U.FaceMono) (g : K.F) : (support U g).FaceMono where
  src := hu.src
  tgt := hu.tgt
  first x := hu.first (x.getD g)
  middle x := hu.middle (x.getD g)
  last x := hu.last (x.getD g)

end SHIGURE.Diagnostic.Duplicate
