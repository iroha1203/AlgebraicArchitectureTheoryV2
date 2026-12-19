import Formal.SHIGURE.Part5.Transport.IntertwiningPins

/-!
# 構成14.10c　全生記録の比較の係数変更

## Implementation notes

行列の評価、共有名の全ベクトル、パラメータの値に対し、それぞれ係数環の制限を計算する。
基礎環を変えたときに新たに許容される記録についても同じ証明を用いる。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining

variable {D : Input k}

/-- 逆比較の行列を移すと、移した行列の逆になる。 -/
theorem label_symm_map {i j : D.Index} (b : R →+* S) (f : Label D R i j) :
    f.symm.map b = (f.map b).symm := by
  have e : (f.symm.map b).trans (f.map b) = Label.identity D S j := by
    rw [← Label.map_trans, Label.symm_trans, Label.map_identity]
  calc
    f.symm.map b = (f.symm.map b).trans ((f.map b).trans (f.map b).symm) := by
      rw [Label.trans_symm, Label.trans_identity]
    _ = _ := by rw [← Label.trans_assoc, e, Label.identity_trans]

/-- 全ベクトルを固定する比較は、係数環の変更後にも同じ名前を固定する。 -/
theorem pins_map {i j : D.Index} (b : R →+* S) {f : Label D R i j}
    {N : D.Index → D.shape.Vertex → Type u}
    {pos : (a : D.Index) → (v : D.shape.Vertex) → N a v →
      (theory D a v).obj.signature.SortType}
    {A : OriginalNameIndex D.spec D.shape D.same D.original.theory N pos} (h : Pins f A) :
    Pins (f.map b) A := by
  intro K _ _ v p
  letI : Algebra R K := Algebra.compHom K b
  exact (congrFun (act_map b f v K) _).trans (h K v p)

variable [Algebra k R] [Algebra k S]

/-- 行列の係数を移す操作と全ベクトルへの適用の一致。 -/
theorem edgeAt_map (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (h : P.shape = Q) (x : P.RawData R) (e : Q.Edge) (b : R →ₐ[k] S)
    (K : Type u) [CommRing K] [Algebra S K] :
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    edgeAt P Q h (x.mapCoefficients b) e K = edgeAt P Q h x e K := by
  cases h
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  funext ⟨s,p⟩
  change (⟨_,((x.matrices e).map b.toRingHom).toNatural.app K s p⟩ :
    Σ s, Fin (P.rank e.2.1 s) → K) = _
  rw [StateMatrices.toNatural_map]
  rfl

/-- 保持された値は係数代数の構造射で読む。 -/
theorem valueAt_map (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (h : P.shape = Q) (x : P.RawData R) (v : Q.Vertex) (b : R →ₐ[k] S)
    (K : Type u) [CommRing K] [Algebra S K] :
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    valueAt P Q h (x.mapCoefficients b) v K = valueAt P Q h x v K := by
  cases h
  funext ⟨p,hp⟩
  subst v
  rfl

/-- 全比較の各可換式を同時に係数変更する。 -/
theorem forward_map (b : R →ₐ[k] S) {t : Terms D}
    {x y : Raw D R} {f : Label D R x.index y.index} (h : Forward t x y f) :
    Forward t (rawMap D b x) (rawMap D b y) (f.map b.toRingHom) := by
  refine ⟨primitive_map b h.primitive,?_,pins_map _ h.source,pins_map _ h.target,
    pins_map _ h.fixed,?_⟩
  · intro e K _ _ p
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    have E (z : Raw D R) : step (rawMap D b z) e K = step z e K :=
      edgeAt_map _ _ _ _ _ b K
    rw [E, E, act_map, act_map]
    exact h.square e K p
  · intro K _ _ v p
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    have E (z : Raw D R) : value (rawMap D b z) v K = value z v K :=
      valueAt_map _ _ _ _ _ b K
    rw [E, E, act_map]
    exact h.parameter K v p

/-- 許容性によらず生記録間の比較の両方向を送る。 -/
theorem matches_map (b : R →ₐ[k] S) {t : Terms D}
    {x y : Raw D R} {f : Label D R x.index y.index} (h : Matches t x y f) :
    Matches t (rawMap D b x) (rawMap D b y) (f.map b.toRingHom) :=
  ⟨forward_map b h.1,by rw [← label_symm_map]; exact forward_map b h.2⟩


end Intertwining
end SHIGURE.Transport.Constraint
