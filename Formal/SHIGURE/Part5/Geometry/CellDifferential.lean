import Formal.SHIGURE.Part5.Geometry.CellTerm

/-!
# 構成16.8・D.7　有限直和上の交代和

## Implementation notes

微分を成分で指定するため、有限直和の余積としての記述よりも積としての普遍性を用いる。
二乗の計算では、セルの等式を制限の段階で使い、依存型の射影の移送を避ける。
-/

open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w
namespace SHIGURE.Diagnostic.CellSheaf

variable {S L : Type u} {C : Type v} [Category.{w} C] [Preadditive C] [HasFiniteBiproducts C]
  [Finite L] (F : L → (Set S)ᵒᵖ ⥤ C)
  {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 構成16.8 の端点の差。支持の包含は面単調性から得る。 -/
def d₀ : term F U.v ⟶ term F U.e :=
  biproduct.lift (f := entries F U.e) fun i =>
    read F U.v (K.t i.1) i.2 (h.tgt i.1) - read F U.v (K.s i.1) i.2 (h.src i.1)

/-- 構成16.8 の三辺からの交代和。 -/
def d₁ : term F U.e ⟶ term F U.f :=
  biproduct.lift (f := entries F U.f) fun i =>
    read F U.e (K.e01 i.1) i.2 (h.first i.1) -
      read F U.e (K.e02 i.1) i.2 (h.middle i.1) +
      read F U.e (K.e12 i.1) i.2 (h.last i.1)

/-- 構成16.8 の各辺の端点差。 -/
theorem d₀_proj (e : K.E) (l : L) :
    d₀ F U h ≫ proj F U.e e l =
      read F U.v (K.t e) l (h.tgt e) - read F U.v (K.s e) l (h.src e) :=
  biproduct.lift_π _ _

/-- 構成16.8 の各面の交代和。 -/
theorem d₁_proj (f : K.F) (l : L) :
    d₁ F U h ≫ proj F U.f f l =
      read F U.e (K.e01 f) l (h.first f) -
        read F U.e (K.e02 f) l (h.middle f) + read F U.e (K.e12 f) l (h.last f) :=
  biproduct.lift_π _ _

/-- 構成16.8 の辺を経由した二段の制限。 -/
theorem d₀_read (e : K.E) (l : L) {V : Set S} (d : V ⊆ U.e e) :
    d₀ F U h ≫ read F U.e e l d =
      read F U.v (K.t e) l (d.trans (h.tgt e)) -
      read F U.v (K.s e) l (d.trans (h.src e)) := by
  rw [read_eq, ← Category.assoc, d₀_proj, Preadditive.sub_comp, read_map, read_map]

/-- 構成16.8 の二乗零。三頂点でそれぞれ二つの経路が同じ制限を与える。 -/
theorem d₀_d₁ : d₀ F U h ≫ d₁ F U h = 0 := by
  apply ext
  intro f l
  rw [Category.assoc, d₁_proj, Preadditive.comp_add, Preadditive.comp_sub,
    d₀_read, d₀_read, d₀_read, Limits.zero_comp,
    read_congr F U.v l _ ((h.middle f).trans (h.src _)) (K.v0 f),
    read_congr F U.v l _ ((h.last f).trans (h.src _)) (K.v1 f),
    read_congr F U.v l _ ((h.last f).trans (h.tgt _)) (K.v2 f)]
  abel

/-- 構成16.8 の三項の層と微分。 -/
def short : ShortComplex C := ShortComplex.mk (d₀ F U h) (d₁ F U h) (d₀_d₁ F U h)

/-- 構成16.8 の整数次数の複体。 -/
abbrev complex := Three.complex (short F U h)

end SHIGURE.Diagnostic.CellSheaf
