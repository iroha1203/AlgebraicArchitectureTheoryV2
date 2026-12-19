import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CoefficientTransport

/-!
# 構成14.10b　局所単項式の係数と印の座標

## Implementation notes

命題7.9の局所自由化で生成辺と観測に同じ座標計算を適用する。
基礎環の点だけでは多項式の係数を検出できないため、係数変更先の多項式環で
一般元を代入する。印と評価にはスキーム上の記録を使い、二段階の引き戻しは
標準比較を通して元の自由化の座標で読む。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
open SHIGURE.ConstrainedChanges.PolynomialNaturalMaps
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
open Carrier
variable {X Y : Scheme.{u}} {E F : Carrier X} {n : ℕ}
  (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
  {R : Type u} [CommRing R]

/-- 構成14.10b の生成辺または観測を環射で制限して一般元で読み取ると、
元の係数切断を自由化して得た各単項式係数の像になる。 -/
theorem coefficient_map (p : E ⟶ F) (h : degree p n)
    (bE : Module.Basis ι Γ(X, U.1) (E.obj.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.obj.val.obj (op U.1)))
    (b : Γ(X, U.1) →+* R) (j : κ) (ν : BoundedMonomial ι n) :
    MvPolynomial.coeff ν.val (extract (restrictNaturalMap b
        (sheafAffineCoordinateNaturalMap p E.finite.quasiCoherent F.finite.quasiCoherent
          U bE bF)) j) =
      b ((boundedPolynomialEquiv Γ(X, U.1) ι n).symm
        (symmetricCoefficientBasisPolynomialEquiv bE bF n
          (symmetricCoefficientSheaf_affineSectionEquiv E.obj F.obj E.finite F.finite U n
            ((symmetricCoefficientSheaf E.obj F.obj n).val.map
              (homOfLE (show U.1 ≤ ⊤ from le_top)).op (coefficients p h))) j) ν) := by
  have hc := symmetricCoefficientSheafNaturalEquiv_monomial E.obj F.obj E.finite F.finite n
    (coefficients p h) U bE bF j ν
  have hp : (symmetricCoefficientSheafNaturalEquiv E.obj F.obj E.finite F.finite n
      (coefficients p h)).val = p :=
    symmetricCoefficientSectionNaturalMap_recover E.obj F.obj E.finite F.finite n p h
  rw [hp] at hc
  rw [extract_restrictNaturalMap, MvPolynomial.coeff_map, hc]
  rfl

variable [Algebra Γ(X, U.1) R] {V : Type v} [Quiver.{v} V] {O : Paths V ⥤ Carrier X}

/-- 構成14.10b の観測に用いる自由化上の代入公式。
一般元で得た多項式を代数の構造射で写してから、実際の点で評価する。 -/
theorem coordinate_eval (p : E ⟶ F)
    (bE : Module.Basis ι Γ(X, U.1) (E.obj.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.obj.val.obj (op U.1)))
    (x : ModulePoint E.obj (sheafAffineAlgebraTest U R)) (j : κ) :
    sheafAffineAlgebraPointEquiv F.obj F.finite.quasiCoherent U bF R
        (p.app _ (sheafAffineAlgebraTest U R) x) j =
      MvPolynomial.eval (sheafAffineAlgebraPointEquiv E.obj E.finite.quasiCoherent U bE R x)
        (MvPolynomial.map (algebraMap Γ(X, U.1) R)
          (sheafAffineGenericPolynomial p E.finite.quasiCoherent F.finite.quasiCoherent
            U bE bF j)) := by
  let c := sheafAffineAlgebraPointEquiv E.obj E.finite.quasiCoherent U bE R
  let read := fun z : ModulePoint E.obj (sheafAffineAlgebraTest U R) =>
    sheafAffineAlgebraPointEquiv F.obj F.finite.quasiCoherent U bF R
      (p.app _ (sheafAffineAlgebraTest U R) z) j
  let N := sheafAffineCoordinateNaturalMap p E.finite.quasiCoherent F.finite.quasiCoherent U bE bF
  rw [MvPolynomial.eval_map]
  change read x = MvPolynomial.aeval (c x) (extract N j)
  rw [evaluate_extract_apply]
  have app (z : ι → R) : N.app R z j = read (c.symm z) := rfl
  rw [app,c.symm_apply_apply]

/-- 構成14.10b の評価を任意の係数代数で計算する。観測の全係数を代数の
構造射で写し、状態写像を施した印の座標を代入する。 -/
theorem value_eval (x : Step O (points (sheafAffineAlgebraTest U R))) (a : Paths V)
    (bE : Module.Basis ι Γ(X, U.1) ((x.dst.left.obj a).obj.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) ((O.obj a).obj.val.obj (op U.1))) (j : κ) :
    sheafAffineAlgebraPointEquiv (O.obj a).obj (O.obj a).finite.quasiCoherent U bF R
        (x.value a) j =
      MvPolynomial.eval
        (sheafAffineAlgebraPointEquiv (x.dst.left.obj a).obj
          (x.dst.left.obj a).finite.quasiCoherent U bE R
          ((points (sheafAffineAlgebraTest U R)).map (x.h a) (x.mark a)))
        (MvPolynomial.map (algebraMap Γ(X, U.1) R)
          (sheafAffineGenericPolynomial (x.dst.obs a) (x.dst.left.obj a).finite.quasiCoherent
            (O.obj a).finite.quasiCoherent U bE bF j)) :=
  coordinate_eval U (R := R) (x.dst.obs a) bE bF
    ((points (sheafAffineAlgebraTest U R)).map (x.h a) (x.mark a)) j

/-- 構成14.10b の印の輸送に用いる標準比較。新しいテストが元のテストに
一致する同定を付けてから引き戻せば、元のスライスの射による輸送を回復する。 -/
private theorem mark_over {T S : Scheme.{u}} {q : T ⟶ X} (f : Y ⟶ X) (g : S ⟶ Y)
    {r : S ⟶ X} (e : g ≫ f = r) (t : Over.mk r ⟶ Over.mk q) (E : Carrier X)
    (x : ModulePoint E.obj q) :
    (mark f (g := g) (eqToHom (congrArg (fun z => Over.mk z) e) ≫ t)).app E x ≫
      (Scheme.Modules.pullbackComp g f).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr e).hom.app E.obj =
        modulePointPullbackOver t E.obj x := by
  subst r
  simp only [eqToHom_refl, Category.id_comp, Scheme.Modules.pullbackCongr, eqToIso.hom,
    NatTrans.id_app, Category.comp_id]
  change (modulePointPullbackOver t E.obj x ≫ (Scheme.Modules.pullbackComp g f).inv.app E.obj) ≫
    (Scheme.Modules.pullbackComp g f).hom.app E.obj = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

variable {R' : Type u} [CommRing R'] [Algebra Γ(X, U.1) R']
  (φ : R →ₐ[Γ(X, U.1)] R') (f : Y ⟶ X) (g : Spec (.of R') ⟶ Y)
  (e : g ≫ f = sheafAffineAlgebraTest U R')

/-- 構成14.10b の印の各座標は係数代数の射で移る。テストの分解に対し
引き戻しの標準比較を使うので、基底を選び直す必要がない。 -/
theorem mark_coordinates (E : Carrier X)
    (bE : Module.Basis ι Γ(X, U.1) (E.obj.val.obj (op U.1)))
    (x : ModulePoint E.obj (sheafAffineAlgebraTest U R)) :
    sheafAffineAlgebraPointEquiv E.obj E.finite.quasiCoherent U bE R'
      ((mark f (g := g) (eqToHom (congrArg (fun z => Over.mk z) e) ≫
        sheafAffineAlgebraTestMap U φ)).app E x ≫
        (Scheme.Modules.pullbackComp g f).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr e).hom.app E.obj) =
      φ ∘ sheafAffineAlgebraPointEquiv E.obj E.finite.quasiCoherent U bE R x := by
  rw [mark_over]
  exact sheafAffineAlgebraPointEquiv_natural E.obj E.finite.quasiCoherent U bE φ x

/-- 構成14.10b の生記録の評価も、印と同じ係数代数の射で成分ごとに移る。 -/
theorem value_coordinates (x : Step O (points (sheafAffineAlgebraTest U R))) (a : Paths V)
    (bF : Module.Basis κ Γ(X, U.1) ((O.obj a).obj.val.obj (op U.1))) :
    sheafAffineAlgebraPointEquiv (O.obj a).obj (O.obj a).finite.quasiCoherent U bF R'
      ((Change.send (pull f) (mark f (g := g) (eqToHom (congrArg (fun z => Over.mk z) e) ≫
        sheafAffineAlgebraTestMap U φ)) x).value a ≫
        (Scheme.Modules.pullbackComp g f).hom.app (O.obj a).obj ≫
        (Scheme.Modules.pullbackCongr e).hom.app (O.obj a).obj) =
      φ ∘ sheafAffineAlgebraPointEquiv (O.obj a).obj (O.obj a).finite.quasiCoherent U bF R
        (x.value a) := by
  rw [Change.value_send]
  exact mark_coordinates U φ f g e (O.obj a) bF (x.value a)

end SHIGURE.Transport.Execution.Marked.Poly
