import Formal.SHIGURE.Part5.Transport.EndpointKernel
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Functor.Const

/-!
# 定理15.12　三点モデルで適合部分群が正規にならない例

## Implementation notes

恒等操作と一元集合への定数観測を任意の写像が保つので、三点モデルを `Type` の
`Fin 3` で表す。本文の点 1, 2, 3 に添字 0, 1, 2 を対応させる。
適合部分群を初めから対角と置くと端点の観測核との関係を検査できないため、
定値関手の核から置換群への同型を作り、適合部分群の像を求める。
-/

open CategoryTheory

noncomputable section
namespace SHIGURE.Transport.Endpoint.Three

/-- 定理15.12 の三点例が指定する一つの点への観測関手。 -/
def observe : Type ⥤ Type := (Functor.const (Type)).obj Unit

/-- 定理15.12 の三点例で、すべての写像が恒等操作と定数観測を保つ。
右辺の観測後の射は本文の一つの点への関手から得る。 -/
theorem preserves (f : Fin 3 ⟶ Fin 3) (x : Fin 3) :
    f (id x) = id (f x) ∧ (fun _ : Fin 3 => ()) (f x) = observe.map f () :=
  ⟨rfl, rfl⟩

/-- 定理15.12 の三点例では定値関手によりすべての自己同型が核に入る。 -/
theorem invisible_eq_top : invisible observe (Fin 3) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro a
  exact MonoidHom.mem_ker.mpr rfl

/-- 定理15.12 の三点例の端点観測核。全置換が許されることは
`invisible_eq_top` と型の自己同型の置換表示から従う。 -/
def kernelEquiv : invisible observe (Fin 3) ≃* Equiv.Perm (Fin 3) :=
  ((MulEquiv.subgroupCongr invisible_eq_top).trans Subgroup.topEquiv).trans Aut.mulEquivPerm

/-- 定理15.12 の三点例で、核の元の置換表示は元の作用を保つ。 -/
theorem kernelEquiv_apply (a : invisible observe (Fin 3)) (x : Fin 3) :
    kernelEquiv a x = a.val.hom x := rfl

/-- 定理15.12 の三点例で、与えられた置換から得る核の元の作用。 -/
theorem kernelEquiv_symm_apply (p : Equiv.Perm (Fin 3)) (x : Fin 3) :
    (kernelEquiv.symm p).val.hom x = p x := rfl

/-- 定理15.12 の三点例の K を両端の `kernelEquiv` で表示する。 -/
def pairEquiv : Pair observe (Fin 3) (Fin 3) ≃* Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) :=
  kernelEquiv.prodCongr kernelEquiv

/-- 定理15.12 の三点例における K の置換表示の計算式。 -/
theorem pairEquiv_apply (g : Pair observe (Fin 3) (Fin 3)) :
    pairEquiv g = (kernelEquiv g.1, kernelEquiv g.2) := rfl

/-- 定理15.12 の三点例で、恒等比較の適合条件は左右の置換の一致になる。 -/
theorem mem_compatible_iff (g : Pair observe (Fin 3) (Fin 3)) :
    g ∈ compatible observe (Iso.refl (Fin 3)) ↔ (pairEquiv g).1 = (pairEquiv g).2 := by
  rw [mem_compatible, Iso.refl_hom, Category.comp_id, Category.id_comp, pairEquiv_apply]
  change g.1.val.hom = g.2.val.hom ↔ kernelEquiv g.1 = kernelEquiv g.2
  rw [kernelEquiv.injective.eq_iff]
  exact ⟨fun h => Subtype.ext (Iso.ext h), fun h => h ▸ rfl⟩

/-- 定理15.12 の三点例の L の像は、恒等準同型のグラフである対角部分群。 -/
theorem map_compatible :
    (compatible observe (Iso.refl (Fin 3))).map pairEquiv.toMonoidHom =
      (MonoidHom.id (Equiv.Perm (Fin 3))).graph := by
  ext p
  rw [Subgroup.mem_map_equiv, mem_compatible_iff, pairEquiv.apply_symm_apply]
  rfl

/-- 定理15.12 の三点例で本文の巡回置換 (123) を二つの互換の積で表す。 -/
def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- 定理15.12 の三点例で本文の互換 (12) を表す。 -/
def swap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- 定理15.12 の三点例で、共役した互換は元の互換と添字 0 の像が異なる。 -/
theorem conjugate_ne_swap : cycle * swap * cycle⁻¹ ≠ swap := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h)

/-- 定理15.12 の三点例で、対角の互換を左端だけで共役すると適合しなくなる。 -/
theorem conjugate_not_mem :
    pairEquiv.symm (cycle, 1) * pairEquiv.symm (swap, swap) * (pairEquiv.symm (cycle, 1))⁻¹ ∉
      compatible observe (Iso.refl (Fin 3)) := by
  rw [mem_compatible_iff, map_mul, map_mul, map_inv, pairEquiv.apply_symm_apply,
    pairEquiv.apply_symm_apply]
  change cycle * swap * cycle⁻¹ ≠ (1 : Equiv.Perm (Fin 3)) * swap * 1⁻¹
  rw [one_mul, inv_one, mul_one]
  exact conjugate_ne_swap

/-- 定理15.12 の三点例の主張。本文の具体的な置換による共役が正規性を破る。 -/
theorem not_normal : ¬ (compatible observe (Iso.refl (Fin 3))).Normal := by
  intro h
  apply conjugate_not_mem
  apply h.conj_mem
  rw [mem_compatible_iff, pairEquiv.apply_symm_apply]

end SHIGURE.Transport.Endpoint.Three
