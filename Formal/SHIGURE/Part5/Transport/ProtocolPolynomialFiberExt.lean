import Formal.SHIGURE.Part5.Transport.MarkedProtocolSolutions

/-!
# 構成14.10b　同定と全比較による解族関手の外延性

## Implementation notes

係数変更と宣言制限の二通りの合成の照合に用いる。対象の等号には
指定した値と端点同定を、射の等号には全記録の比較を用いる。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}

open CategoryTheory.Limits SHIGURE.ConstrainedChanges

/-- 対象を同定してから射を比較する形の関手の外延性。 -/
theorem functor_ext {A B : Type*} [Category A] [Category B] {F G : A ⥤ B}
    (h : ∀ x, F.obj x = G.obj x) (m : ∀ {x y} (f : x ⟶ y), HEq (F.map f) (G.map f)) :
    F = G := by
  refine CategoryTheory.Functor.ext h ?_
  intro x y f
  have aux {a b c d : B} (p : a = b) (q : c = d) {u : a ⟶ c} {v : b ⟶ d}
      (e : HEq u v) : u = eqToHom p ≫ v ≫ eqToHom q.symm := by
    subst b d
    simpa using eq_of_heq e
  exact aux (h x) (h y) (m f)

variable {A B : Type*} [Groupoid A] [Category B] {F : A ⥤ Core B}
    {a : Core B} {E : Type*} {t : EndpointFiber F a ⥤ Discrete E} {s : Set E}

/-- 記録と固定同定で第一の引き戻しの対象を復元する。 -/
theorem end_ext {x y : EndpointFiber F a} (h : x.fst = y.fst)
    (e : HEq x.iso.hom.iso.hom y.iso.hom.iso.hom) : x = y := by
  obtain ⟨x,⟨⟨⟩⟩,i⟩ := x
  obtain ⟨y,⟨⟨⟩⟩,j⟩ := y
  change x = y at h
  subst y
  have hi : i = j := Iso.ext (Core.hom_ext (eq_of_heq e))
  rw [hi]

/-- 記録と固定同定に加え条件を満たす値を照合する。 -/
theorem sol_ext {x y : ConditionalFiber F a t s} (h : x.fst.fst = y.fst.fst)
    (e : HEq x.fst.iso.hom.iso.hom y.fst.iso.hom.iso.hom)
    (v : x.snd.as.val = y.snd.as.val) : x = y := by
  have h₁ := end_ext h e
  have h₂ : x.snd = y.snd := Discrete.ext (Subtype.ext v)
  obtain ⟨x,b,i⟩ := x
  obtain ⟨y,c,j⟩ := y
  change x = y at h₁
  change b = c at h₂
  subst y c
  rw [show i = j from Iso.ext (Subsingleton.elim _ _)]

/-- 二重の引き戻しの射を記録の比較に帰着する。 -/
theorem comparison_ext {x y z w : ConditionalFiber F a t s} (hx : x = z) (hy : y = w)
    {f : x ⟶ y} {g : z ⟶ w} (h : HEq f.fst.fst g.fst.fst) : HEq f g := by
  subst z w
  exact heq_of_eq (CategoricalPullback.hom_ext
    (CategoricalPullback.hom_ext (eq_of_heq h) (Subsingleton.elim _ _)) (Subsingleton.elim _ _))

end SHIGURE.Transport.Execution.Marked.Poly
