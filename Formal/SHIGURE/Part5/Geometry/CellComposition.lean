import Formal.SHIGURE.Part5.Geometry.CellChange

/-!
# 付録D.2・定理16.9　診断複体の基底変更同型の合成則

## Implementation notes

二段の逆像と合成射による逆像の比較には自然同型 `j` を用いる。逆像関手の
選び方に依存する等式を要求すると、随伴で構成した逆像に適用できなくなる。
mathlib の `NatIso.mapHomologicalComplex` でこの同型を複体に移し、
有限直和への射影で各読み出しの合成則を使う。これにより三重の重なり上で
複体の射を直接比較できる。
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v w v' w' v'' w''
namespace SHIGURE.Diagnostic.CellSheaf

variable {S L : Type u}
  {C : Type v} [Category.{w} C] [Preadditive C]
  {D : Type v'} [Category.{w'} D] [Preadditive D]
  {E : Type v''} [Category.{w''} E] [Preadditive E]
  (F : L → (Set S)ᵒᵖ ⥤ C) (G : L → (Set S)ᵒᵖ ⥤ D) (H : L → (Set S)ᵒᵖ ⥤ E)
  (T : C ⥤ D) (T' : D ⥤ E) (T'' : C ⥤ E) [T.Additive] [T'.Additive] [T''.Additive]
  (j : T ⋙ T' ≅ T'')

/-- 付録D.2 の比較に使う複体の同型。逆像の加法性と合成の自然同型を用いる。 -/
def compIso (X : CochainComplex C ℤ) :
    (T'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≅
        (T''.mapHomologicalComplex (ComplexShape.up ℤ)).obj X :=
  (NatIso.mapHomologicalComplex j (ComplexShape.up ℤ)).app X

/-- 付録D.2 の `compIso` の次数成分は逆像の合成の比較である。 -/
theorem compIso_hom_f (X : CochainComplex C ℤ) (n : ℤ) :
    (compIso T T' T'' j X).hom.f n = j.hom.app (X.X n) := rfl

variable [Finite L] [HasFiniteBiproducts C] [HasFiniteBiproducts D] [HasFiniteBiproducts E]
  (e : ∀ l, F l ⋙ T ≅ G l) (e' : ∀ l, G l ⋙ T' ≅ H l) (e'' : ∀ l, F l ⋙ T'' ≅ H l)
  (hc : ∀ l V, T'.map ((e l).hom.app V) ≫ (e' l).hom.app V =
    j.hom.app ((F l).obj V) ≫ (e'' l).hom.app V)

include hc

/-- 付録D.2 の各支持での根の層の合成則 `hc` から、構成16.8 の有限直和の
比較 `termIso` の合成則を導く。 -/
theorem termIso_comp {I : Type*} [Finite I] (a : I → Set S) :
    T'.map (termIso F G T e a).hom ≫ (termIso G H T' e' a).hom =
      j.hom.app (term F a) ≫ (termIso F H T'' e'' a).hom := by
  apply ext
  intro i l
  rw [Category.assoc, termIso_hom_proj, ← Category.assoc, ← T'.map_comp,
    termIso_hom_proj, T'.map_comp, Category.assoc, hc, Category.assoc,
    termIso_hom_proj, ← j.hom.naturality_assoc]
  rfl

/-- 付録D.2 の三重の重なりで使う定理16.9 の比較 `complexIso` の合成則。
各支持での合成則 `hc` を頂点・辺・面に適用し、構成16.8 の面単調性により
微分と可換な射の等式を得る。 -/
theorem complexIso_comp {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    (T'.mapHomologicalComplex (ComplexShape.up ℤ)).map (complexIso F G T e U h).hom ≫
      (complexIso G H T' e' U h).hom =
        (compIso T T' T'' j (complex F U h)).hom ≫ (complexIso F H T'' e'' U h).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  match n with
  | 0 => exact termIso_comp F G H T T' T'' j e e' e'' hc U.v
  | 1 => exact termIso_comp F G H T T' T'' j e e' e'' hc U.e
  | 2 => exact termIso_comp F G H T T' T'' j e e' e'' hc U.f
  | .ofNat (_n + 3) => exact (isZero_zero E).eq_of_tgt _ _
  | .negSucc _n => exact (isZero_zero E).eq_of_tgt _ _

end SHIGURE.Diagnostic.CellSheaf
