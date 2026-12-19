import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialLinear
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates

/-!
# 構成14.10b　負元による線形性の検査

## Implementation notes

第7章の二つの局所基底の計算で用いる負元の式を、線形性の必要条件に使う。
局所表示は切断、基底変更、係数環への同型の順に得る。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}

open Opposite

/-- 第7章のアフィン座標は負元を保つ。 -/
theorem affine_neg (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S]
    (x : ModulePoint E (sheafAffineAlgebraTest U S)) :
    sheafAffineAlgebraPointEquiv E qc U b S (-x) =
      -sheafAffineAlgebraPointEquiv E qc U b S x := by
  let g := sheafAffineAlgebraTest U S
  let V : (Spec (.of S)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have inside : V.1 ≤ g ⁻¹ᵁ U.1 := by
    have h : g = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) S)) ≫ U.property.fromSpec := rfl
    simp only [h, V, Scheme.Hom.comp_preimage,
      U.property.fromSpec_preimage_self, Scheme.Hom.preimage_top, le_refl]
  let A := Γ(Spec (.of S), ⊤)
  letI : Algebra Γ(X, U.1) A := (g.appLE U.1 V.1 inside).hom.toAlgebra
  let e := affinePullbackSectionsEquiv g E qc U V inside
  change (fun i => (Scheme.ΓSpecIso (.of S)).hom
      ((b.baseChange A).equivFun (e.symm (modulePointTopEquiv E g (-x))) i)) =
    -(fun i => (Scheme.ΓSpecIso (.of S)).hom
      ((b.baseChange A).equivFun (e.symm (modulePointTopEquiv E g x)) i))
  have hn : modulePointTopEquiv E g (-x) = -modulePointTopEquiv E g x := by
    rw [modulePointTopEquiv_apply, modulePointTopEquiv_apply]
    rfl
  rw [hn]
  simp only [map_neg, Pi.neg_apply]
  rfl

/-- 状態写像の候補は全テストで負元を保つ必要がある。 -/
theorem linear_neg {A B : Carrier X} {h : A ⟶ B} (hl : Carrier.linearMaps X h)
    {T : Scheme.{u}} (p : T ⟶ X) (x : ModulePoint A.obj p) :
    (Carrier.points p).map h (-x) = -(h.app T p x) := by
  obtain ⟨a,rfl⟩ := hl
  exact Preadditive.neg_comp _ _
end SHIGURE.Transport.Execution.Marked.Poly
