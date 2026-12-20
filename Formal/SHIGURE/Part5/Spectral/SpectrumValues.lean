import Formal.SHIGURE.Part5.Spectral.SpectrumComplex
import Formal.SHIGURE.Part5.Spectral.FramePoint

/-!
# 定理D.8・16.32　相異なる固有値の和集合と関数の制限

## Implementation notes

支持内の少なくとも一つの作用素の固有値であることを集合の所属条件とする。
固有値を与える因子を添字に含めると、同じ値が複数の因子に現れたときに
別々の座標ができてしまう。補題D.6 の根集合との比較には両向きの包含を使い、
どちらの表示でも同じ体の元で関数を評価する。係数の宇宙は
`RootFamily.valueSystem` とそろえて小 étale 層の茎に接続する。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
    {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ} {B : Scheme.{u}}
    {b : B ⟶ Spec (CommRingCat.of k)} {L S : Type u}
    {r : L → S → sig.SortType} (t : ∀ l s, Unary k sig (r l s) (r l s))
    (E : SchemeRealization P rank b) {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

/-- 定理D.8 の固有値の和集合。構成D.7 の自己射を第6章の実現の点上で読む。 -/
def eigenvalues (l : L) (V : Set S) : Set Ω :=
  {μ | ∃ s ∈ V, Module.End.HasEigenvalue
    (pointMatrix ((t l s).sheafMap E) (E.property.1 (r l s)) x).toLin' μ}

/-- 定理16.32 の `eigenvalues` の所属判定。点上のフレームは局所自由性から得る。 -/
theorem mem_eigenvalues (l : L) (V : Set S) (μ : Ω) :
    μ ∈ eigenvalues t E x l V ↔ ∃ s ∈ V, Module.End.HasEigenvalue
      (pointMatrix ((t l s).sheafMap E) (E.property.1 (r l s)) x).toLin' μ := Iff.rfl

/-- 定理D.8 の face に沿う包含。同じ作用素を大きい支持でも使う。 -/
theorem eigenvalues_mono (l : L) {V W : Set S} (e : V ⊆ W) :
    eigenvalues t E x l V ⊆ eigenvalues t E x l W := by
  rintro μ ⟨s, hs, hμ⟩
  exact ⟨s, e hs, hμ⟩

variable (Λ : Type u) [Ring Λ]

/-- 定理D.8 の固有値集合上の関数加群。任意の係数環で包含に沿って制限する。 -/
def eigenvalueSystem (l : L) : (Set S)ᵒᵖ ⥤ ModuleCat.{u+1} Λ where
  obj V := ModuleCat.of Λ (eigenvalues t E x l V.unop → ULift.{u+1} Λ)
  map f := ModuleCat.ofHom (LinearMap.funLeft Λ (ULift.{u+1} Λ)
    (Set.inclusion (eigenvalues_mono t E x l (leOfHom f.unop))))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 定理D.8 の `eigenvalueSystem` の各項。係数を茎と同じ宇宙へ移す。 -/
theorem eigenvalueSystem_obj (l : L) (V : Set S) :
    (eigenvalueSystem t E x Λ l).obj (op V) =
      ModuleCat.of Λ (eigenvalues t E x l V → ULift.{u+1} Λ) := rfl

/-- 定理D.8 の微分の各項で使う制限は、支持の包含のもとで同じ固有値を評価する。 -/
theorem eigenvalueSystem_map_apply (l : L) {V W : Set S} (e : V ⊆ W)
    (g : eigenvalues t E x l W → ULift.{u+1} Λ) (μ : eigenvalues t E x l V) :
    (eigenvalueSystem t E x Λ l).map (homOfLE e).op g μ =
      g (Set.inclusion (eigenvalues_mono t E x l e) μ) := rfl

variable [Finite S]

/-- 定理D.8・16.32 の根の同定。構成D.7 の有限積が体上で消えることは、
支持内のいずれかの自己射の特性多項式が消えることと同値である。 -/
theorem values_polynomial (l : L) (V : Set S) :
    values (polynomial t E l V) (Scalar.toChartMap x) = eigenvalues t E x l V := by
  ext μ
  rw [mem_values, polynomial, RootFamily.product_eq, Polynomial.map_prod, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff, mem_eigenvalues]
  constructor
  · rintro ⟨s, _, hs⟩
    exact ⟨s, s.property, (eval_characteristic_eq_zero_iff_hasEigenvalue
      ((t l s).sheafMap E) (E.property.1 (r l s)) x μ).mp hs⟩
  · rintro ⟨s, hs, hμ⟩
    exact ⟨⟨s, hs⟩, by simp, (eval_characteristic_eq_zero_iff_hasEigenvalue
      ((t l s).sheafMap E) (E.property.1 (r l s)) x μ).mpr hμ⟩

/-- 定理D.8 の補題D.6 との比較。有限支持の根と固有値の同定は全ての制限と可換。 -/
def valueSystemIso (l : L) :
    RootFamily.valueSystem (polynomial t E) (polynomial_dvd t E) (Scalar.toChartMap x) Λ l ≅
      eigenvalueSystem t E x Λ l :=
  NatIso.ofComponents (fun V =>
    { hom := ModuleCat.ofHom (LinearMap.funLeft Λ (ULift.{u+1} Λ)
        (Set.inclusion (values_polynomial t E x l V.unop).symm.subset))
      inv := ModuleCat.ofHom (LinearMap.funLeft Λ (ULift.{u+1} Λ)
        (Set.inclusion (values_polynomial t E x l V.unop).subset))
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

/-- 定理D.8 の `valueSystemIso` の評価。有限支持上の固有値に同じ根の係数を与える。 -/
theorem valueSystemIso_hom_app_apply (l : L) (V : Set S)
    (g : values (polynomial t E l V) (Scalar.toChartMap x) → ULift.{u+1} Λ)
    (μ : eigenvalues t E x l V) :
    (valueSystemIso t E x Λ l).hom.app (op V) g μ =
      g (Set.inclusion (values_polynomial t E x l V).symm.subset μ) := rfl

/-- 定理D.8 の `valueSystemIso` の逆写像。有限支持の各根を固有値として評価する。 -/
theorem valueSystemIso_inv_app_apply (l : L) (V : Set S)
    (g : eigenvalues t E x l V → ULift.{u+1} Λ)
    (μ : values (polynomial t E l V) (Scalar.toChartMap x)) :
    (valueSystemIso t E x Λ l).inv.app (op V) g μ =
      g (Set.inclusion (values_polynomial t E x l V).subset μ) := rfl

end SHIGURE.Diagnostic.Spectral
