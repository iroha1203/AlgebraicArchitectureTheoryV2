import Formal.SHIGURE.Part5.Spectral.UnarySections

/-!
# 構成D.7・16.31　原始線形式と係数スキームの変更

## Implementation notes

任意の試験射について層の射を比較するため、引き戻しと順像の随伴を使う。
アフィン開上のテンソル積表示に依存すると、随伴の単位を任意の開集合で
直接評価できない。そこで第6章の `pullbackSection` で原始操作と係数を運び、
逆像開集合の場合にその制限写像が恒等となることを使う。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.RealizationFamilies

universe u
namespace SHIGURE.Diagnostic.Spectral.Unary

variable {X Y : Scheme.{u}}

/-- 構成D.7 の係数変更に使う補題。任意の加群層で、随伴の単位の線形性と
開集合への制限の半線形性を合成する。 -/
private theorem pullbackSection_smul (f : Y ⟶ X) (M : X.Modules)
    {U : X.Opens} {V : Y.Opens} (inside : V ≤ f ⁻¹ᵁ U) (r : Γ(X, U))
    (x : M.val.obj (op U)) :
    pullbackSection f M U V inside (r • x) =
      f.appLE U V inside r • pullbackSection f M U V inside x := by
  have scalar := (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app
    (op U)).hom.map_smul r x
  change ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE inside).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) (r • x)) = _
  rw [scalar]
  exact ((Scheme.Modules.pullback f).obj M).map_smul (homOfLE inside) (f.app U r) _

/-- 定理D.8 の基底変更に使う補題。任意の加群層で、逆像開集合までの
引き戻しは随伴の単位そのものになる。 -/
private theorem pullbackSection_preimage (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (x : M.val.obj (op U)) :
    pullbackSection f M U (f ⁻¹ᵁ U) le_rfl x =
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) x) := by
  change ((Scheme.Modules.pullback f).obj M).presheaf.map (𝟙 (op (f ⁻¹ᵁ U)))
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) x) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

variable {k : Type u} [CommRing k] {sig : Signature.{u}} {a d : sig.SortType}
    {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (t : Unary k sig a d) (E : SchemeRealization P rank b) (f : Y ⟶ X)

/-- 構成D.7・16.31 の評価の API 補題。第6章の有限局所自由実現から
各担体の準連接性を得て、任意の試験射に沿って固定引数も同じ式で運ぶ。 -/
theorem eval_pullbackSection {U : X.Opens} {V : Y.Opens} (inside : V ≤ f ⁻¹ᵁ U)
    (x : (E.obj.carrier a).val.obj (op U)) :
    pullbackSection f (E.obj.carrier d) U V inside
        (t.eval (sectionBaseMap b U) (sectionsStructure E.obj U) x) =
      t.eval (sectionBaseMap (f ≫ b) V)
        (sectionsStructure ((schemeRealizationPullback P rank b f).obj E).obj V)
        (pullbackSection f (E.obj.carrier a) U V inside x) := by
  refine eval_semilinear (sectionBaseMap b U) (sectionBaseMap (f ≫ b) V)
    (f.appLE U V inside).hom (sectionsStructure E.obj U)
    (sectionsStructure ((schemeRealizationPullback P rank b f).obj E).obj V)
    (fun s => pullbackSection f (E.obj.carrier s) U V inside)
    (fun r => RingHom.congr_fun (sectionBaseMap_appLE f b inside) r)
    (fun s => by simp only [pullbackSection, map_zero])
    (fun s x y => by simp only [pullbackSection, map_add])
    (fun s => pullbackSection_smul f (E.obj.carrier s) inside) ?_ t x
  rintro (e | q) y
  · exact sectionOperation_pullback f E.obj.carrier (fun s => (E.property.1 s).1.quasiCoherent)
      U V inside (sig.totalArity e) (E.obj.total e) y
  · exact sectionOperation_pullback f E.obj.carrier (fun s => (E.property.1 s).1.quasiCoherent)
      U V inside (sig.quantityArity q) (E.obj.quantity q) y

/-- 構成D.7・16.31 の係数変更に関する主定理。定理D.8・16.32 の任意の
試験射に沿って第6章の実現を引き戻すと、同じ式が引き戻した層の射を与える。 -/
theorem pullback_sheafMap :
    (Scheme.Modules.pullback f).map (t.sheafMap E) =
      t.sheafMap ((schemeRealizationPullback P rank b f).obj E) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (adj.unit.naturality (t.sheafMap E)).symm.trans ?_
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  have h := t.eval_pullbackSection E f (U := U) (V := f ⁻¹ᵁ U) le_rfl x
  rw [pullbackSection_preimage, pullbackSection_preimage] at h
  exact h

end SHIGURE.Diagnostic.Spectral.Unary
