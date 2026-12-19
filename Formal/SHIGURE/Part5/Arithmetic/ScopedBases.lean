import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Formal.SHIGURE.Part5.Arithmetic.ScopedVertexBasis
import Formal.SHIGURE.Part5.Arithmetic.ScopedEdges

/-!
# 構成16.28　全次数の整数基底

## Implementation notes

有限セル表示では零次は整数核の基底、他の三項は固定または禁止された成分を除いた直積基底を使う。全次数の基底を Fin 添字にまとめると、零延長にも空基底を与えて同じ整数複体の算術判定に渡せる。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (L : Layout K) (H : Frame K R) (S : Set L.Candidate)

/-- 構成16.28 の全次数の基底。有限セル表示 h と頂点ごとの有限整数基底 b から作る。 -/
def bases (h : K.IsFinite) (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x)) :
    ∀ k : ℤ, Σ d : ℕ, Basis (Fin d) ℤ ((complex L H S).X k)
  | 0 => by
    haveI := h.vertices
    haveI := h.edges
    exact ⟨_, (vertexBasis L R S r b).map (vertices L H S).symm.toIntLinearEquiv⟩
  | 1 => by
    haveI := h.edges
    letI := Fintype.ofFinite ↥(excluded L S)ᶜ
    exact ⟨_, ((edgeBasis L R S r b).reindex (Finite.equivFin _)).map
      (edges L H S).symm.toIntLinearEquiv⟩
  | 2 => by
    haveI := h.faces
    letI := Fintype.ofFinite ↥(L.P.facesᶜ : Set K.F)
    let a := remainingBasis (fun f => R.A (K.tgt f)) L.P.faces
      (fun f => r (K.tgt f)) (fun f => b (K.tgt f))
    exact ⟨_, (a.reindex (Finite.equivFin _)).map (faces L H S).symm.toIntLinearEquiv⟩
  | 3 => by
    haveI := h.triples
    letI := Fintype.ofFinite ↥(L.P.triplesᶜ : Set K.G)
    let a := remainingBasis (fun g => R.A (K.finish g)) L.P.triples
      (fun g => r (K.finish g)) (fun g => b (K.finish g))
    exact ⟨_, (a.reindex (Finite.equivFin _)).map (triples L H S).symm.toIntLinearEquiv⟩
  | .ofNat (k+4) => by
    haveI := outside L H S ((k+4 : ℕ) : ℤ) (by omega)
    exact ⟨0, Basis.empty _⟩
  | .negSucc k => by
    haveI := outside L H S (.negSucc k) (by omega)
    exact ⟨0, Basis.empty _⟩

/-- 構成16.28 の許可複体は有限セル表示と各頂点の整数基底により各次数で有限自由。 -/
theorem finite_free (h : K.IsFinite) (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))
    (k : ℤ) :
    Module.Finite ℤ ((complex L H S).X k) ∧ Module.Free ℤ ((complex L H S).X k) :=
  ⟨Module.Finite.of_basis (bases L H S h r b k).2, Module.Free.of_basis (bases L H S h r b k).2⟩

end SHIGURE.Ariadne.Integral
