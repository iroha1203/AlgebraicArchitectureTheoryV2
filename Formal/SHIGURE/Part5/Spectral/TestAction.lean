import Formal.SHIGURE.Part5.Spectral.TestRecover
import Formal.SHIGURE.Part5.Spectral.FrameBased

/-!
# 定理D.8・16.32　作用図式とフレーム torsor 上での普遍多項式

## Implementation notes

第6章の作用はスライス圏で X × G を始域とし、正則 torsor は G × X の順で作られる。
両方の順序を扱えるように、任意の試験スキーム上で係数点と群の点を組にして比較する。
普遍実現を引き戻した結果はフレーム torsor の同型を介して商の試験対象で計算し、
各因子の一致には式 (6.4) による基底行列の共役を使う。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.StackGeometry
open CategoryTheory.CartesianMonoidalCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType]
  {L S : Type u} [Finite S] {r : L → S → sig.SortType}
  (t : ∀ l s, Spectral.Unary k sig (r l s) (r l s))
  {B : Scheme.{u}} {b : B ⟶ Spec (CommRingCat.of k)}

omit [Finite sig.SortType] in
/-- 定理D.8 の比較用補題。第6章の係数射の等式による移送は構成D.7 の式を保つ。 -/
private theorem polynomial_baseCongr {c : B ⟶ Spec (CommRingCat.of k)}
    (h : b = c) (E : Marked.SchemeBasedRealization P rank b) :
    Spectral.polynomial t (basedRealizationBaseCongr P rank h E).realization =
      Spectral.polynomial t E.realization := by
  subst c
  rfl

/-- 定理D.8 の比較用補題。第6章の任意の係数点で、正則 torsor 上の軌道写像が
定める商の試験対象の多項式を普遍多項式の引き戻しとして計算する。 -/
theorem product_regular (x : Over.mk b ⟶ Over.mk (basedSchemeBase P rank)) (l : L) (V : Set S) :
    product P rank t ⟨B, regularQuotientObject (basedAction P rank) x⟩ l V =
      (Spectral.polynomial t (basedUniversal P rank) l V).map x.left.appTop.hom := by
  have h := product_of_iso P rank t _ (basedFrameQuotientIso P rank (basedRealizationOfPoint P rank x))
  rw [basedRealizationOfPoint_point] at h
  rw [h]
  have e := polynomial_baseCongr P rank t x.w
    (basedRealizationPullback P rank (universalBasedRealization P rank) x.left)
  exact (congrFun (congrFun e l) V).trans
    (Spectral.polynomial_map t (basedUniversal P rank) x.left (Iso.refl _) l V).symm

/-- 定理D.8 の比較用補題。第6章の基底付き実現を表す係数点で
普遍多項式を引き戻すと、その実現の構成D.7 の多項式を得る。 -/
theorem polynomial_basedPoint (E : Marked.SchemeBasedRealization P rank b) (l : L) (V : Set S) :
    (Spectral.polynomial t (basedUniversal P rank) l V).map
      (basedPoint P rank E).left.appTop.hom = Spectral.polynomial t E.realization l V := by
  rw [← product_regular, product_of_iso P rank t _ (basedFrameQuotientIso P rank E)]

/-- 定理D.8 のフレーム上での一致。第6章の有限局所自由実現について、
フレーム torsor の同変射とその射影による二つの引き戻しを比較する。 -/
theorem polynomial_frameCoefficient (E : SchemeRealization P rank b) (l : L) (V : Set S) :
    (Spectral.polynomial t (basedUniversal P rank) l V).map
        (frameCoefficientMap P rank E).left.appTop.hom =
      (Spectral.polynomial t E l V).map (frameScheme P rank E).hom.appTop.hom := by
  have e := frameCoefficientMap_points P rank E (frameScheme P rank E) (𝟙 _)
  rw [Over.id_left, Category.id_comp] at e
  rw [e, polynomial_basedPoint]
  exact (Spectral.polynomial_map t E (frameScheme P rank E).hom (Iso.refl _) l V).symm

/-- 定理D.8 の比較用補題。第6章の基底付き実現に沿う引き戻しを
構成D.7 の原始式の基底行列から直接計算する。 -/
theorem polynomial_basedPoint_charpoly (E : Marked.SchemeBasedRealization P rank b)
    (l : L) (V : Set S) :
    (Spectral.polynomial t (basedUniversal P rank) l V).map
        (basedPoint P rank E).left.appTop.hom =
      RootFamily.product (fun i s => ((t i s).basedMatrix E).charpoly) l V := by
  rw [polynomial_basedPoint]
  exact congrArg (fun f : L → S → Polynomial Γ(B, ⊤) => RootFamily.product f l V)
    (funext fun i => funext fun s => ((t i s).charpoly_basedMatrix E).symm)

/-- 定理D.8 の作用図式を第6章の任意の係数点と任意のフレーム群の点で評価する。 -/
theorem polynomial_action_points (x : Over.mk b ⟶ Over.mk (basedSchemeBase P rank))
    (g : Over.mk b ⟶ (frameGroup (k := k) (sig := sig) rank).X) (l : L) (V : Set S) :
    (Spectral.polynomial t (basedUniversal P rank) l V).map
        (lift x g ≫ (basedAction P rank).action).left.appTop.hom =
      (Spectral.polynomial t (basedUniversal P rank) l V).map x.left.appTop.hom := by
  let a := fun s => (freeSheafAutomorphismEquiv B (rank s)).symm (frameGroupPoints rank _ g s)
  have hg : frameGroupPoint rank b a = g := by
    apply (frameGroupPoints rank (Over.mk b)).injective
    change (frameGroupPoints rank (Over.mk b)) ((frameGroupPoints rank (Over.mk b)).symm _) = _
    rw [Equiv.apply_symm_apply]
    funext s
    exact (freeSheafAutomorphismEquiv B (rank s)).apply_symm_apply _
  have hx := basedAction_onFrames P rank (basedRealizationOfPoint P rank x) a
  rw [hg] at hx
  rw [← basedRealizationOfPoint_point P rank x, hx, polynomial_basedPoint_charpoly,
    polynomial_basedPoint_charpoly]
  exact congrArg (fun f : L → S → Polynomial Γ(B, ⊤) => RootFamily.product f l V)
    (funext fun i => funext fun s => ((t i s).based_action (basedRealizationOfPoint P rank x) a).2)

/-- 定理D.8・16.32 の右作用と射影に沿う普遍多項式の一致。
第6章の基底付き実現空間とフレーム群の積の大域切断環で成立する。 -/
theorem polynomial_action (l : L) (V : Set S) :
    (Spectral.polynomial t (basedUniversal P rank) l V).map
        (basedAction P rank).action.left.appTop.hom =
      (Spectral.polynomial t (basedUniversal P rank) l V).map
        (fst (Over.mk (basedSchemeBase P rank))
          (frameGroup (k := k) (sig := sig) rank).X).left.appTop.hom := by
  let X := Over.mk (basedSchemeBase P rank)
  let G := (frameGroup (k := k) (sig := sig) rank).X
  have h := polynomial_action_points P rank t (fst X G) (snd X G) l V
  rw [lift_fst_snd, Category.id_comp (basedAction P rank).action] at h
  exact h

/-- 定理D.8 の作用図式を本文の G × X の順序で読む。
第6章の正則 torsor の軌道写像とその射影は同じ普遍多項式を引き戻す。 -/
theorem polynomial_regularOrbit (l : L) (V : Set S) :
    (Spectral.polynomial t (basedUniversal P rank) l V).map
        (regularOrbitMap (basedAction P rank) (𝟙 (Over.mk (basedSchemeBase P rank)))).left.appTop.hom =
      (Spectral.polynomial t (basedUniversal P rank) l V).map
        (regularBaseProjection (frameGroup (k := k) (sig := sig) rank)
          (basedSchemeBase P rank)).left.appTop.hom := by
  let G := frameGroup (k := k) (sig := sig) rank
  let b := basedSchemeBase P rank
  have h := polynomial_action_points P rank t (regularBaseProjection G b ≫ 𝟙 _)
    (regularGroupProjection G b) l V
  exact h.trans (congrArg (fun x : (regularRightTorsor G b).totalOverBase ⟶ Over.mk b =>
    (Spectral.polynomial t (basedUniversal P rank) l V).map x.left.appTop.hom) (Category.comp_id _))

end SHIGURE.Diagnostic.Tests
