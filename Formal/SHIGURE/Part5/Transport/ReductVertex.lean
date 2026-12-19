import Formal.SHIGURE.Part5.Transport.ReductTerms

/-!
# 構成14.10c　生の配列における頂点構造の制限

## Implementation notes

設定14.9(4) で生の記録の比較を制限するため、第8章で保持する座標を第7章の
自然構造の制限から読み戻す。次数の上限は各宣言から引き継ぎ、入力の並べ替えを
単項式の添字にも施す。頂点の Law や辺の残差に関する仮定は使わない。
-/

open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Reduct

open PolynomialSupportedTerminals DeclarationContext Restriction

variable {k R : Type u} [CommRing k] [CommRing R]

/-- 構成14.10c の係数の照合に使う補題。入力の全単射で元に戻る多項式について、
次数内の各単項式の係数を元の座標で読む。 -/
private theorem coeff_recover {I J : Type u} (e : I ≃ J) (d : ℕ) (ν : BoundedMonomial I d)
    {p : MvPolynomial I R} {q : MvPolynomial J R} (h : MvPolynomial.rename e p = q) :
    MvPolynomial.coeff (supportedMonomialEquiv e d ν).val q = MvPolynomial.coeff ν.val p := by
  rw [← h]
  change MvPolynomial.coeff (Finsupp.equivMapDomain e ν.val) (MvPolynomial.rename e p) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain, MvPolynomial.coeff_rename_mapDomain e e.injective]

variable {P : PolynomialDiagramSpec k} (C : Selection P) (x : P.RawData R) (v : P.shape.Vertex)

/-- 構成14.10c の `rawCut` の補題。定義8.5 の未検査の各頂点配列を
命題7.9 の自然構造の制限から抽出した全域操作・量の係数と同定する。 -/
theorem coefficients_cut :
    (rawCut C x).coefficients v =
      boundedCoefficientArrayRestrict (P.degree v) (Selected.names (C.names v)) (x.coefficients v) := by
  have coords := selectedRawData_coordinates P C.names C.trees C.closed C.sorts
    C.totals C.quantities C.extra C.units x
  funext c
  rcases c with ⟨f, j, ν⟩ | ⟨q, j, ν⟩
  · let e := totalRestrictionInputEquiv (Selected.names (C.names v)) (P.rank v) f
    let d := (P.degree v).total f.val
    exact (congrFun coords (.inl ⟨v, .inl ⟨f, j, ν⟩⟩)).trans
      ((boundedPrimitivePolynomialEquiv_total_coeff (P.degree v) (x.coefficients v)
        f.val j (supportedMonomialEquiv e d ν)).symm.trans
        (coeff_recover e d ν (selectedTotal_rename_recover P C.names v (x.vertex v) f j)))
  · let e := quantityRestrictionInputEquiv (Selected.names (C.names v)) (P.rank v) q
    let d := (P.degree v).quantity q.val
    exact (congrFun coords (.inl ⟨v, .inr ⟨q, j, ν⟩⟩)).trans
      ((boundedPrimitivePolynomialEquiv_quantity_coeff (P.degree v) (x.coefficients v)
        q.val j (supportedMonomialEquiv e d ν)).symm.trans
        (coeff_recover e d ν (selectedQuantity_rename_recover P C.names v (x.vertex v) q j)))

/-- 設定14.9(4) の生の比較に使う補題。構成14.10c の宣言制限は、任意の配列から
構成した頂点の自然構造に対し、保持する名前に沿う制限を与える。 -/
theorem vertex_cut :
    (rawCut C x).vertex v = (x.vertex v).restrict (Selected.names (C.names v)) := by
  change (boundedPrimitivePolynomialEquiv (C.spec.degree v) ((rawCut C x).coefficients v)).val = _
  rw [coefficients_cut]
  exact boundedPrimitivePolynomialEquiv_restrict (P.degree v) (Selected.names (C.names v))
    (x.coefficients v)

end SHIGURE.Transport.Constraint.Reduct
