import Formal.SHIGURE.Part5.Transport.TensorFrames
import Formal.SHIGURE.Part2.Descent.FiniteLocallyFree
import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# 定理14.2　有限局所自由なテンソル担体の比較の貼り合わせ

## Implementation notes

付録 B の有限局所自由性が与える主開被覆を係数環の射に沿って引き戻す。
大域写像の候補は第7章の自然同型から取り出せるため、任意の局所座標で
比較式を満たすことと、その式から大域写像が一意に決まることを証明する。
被覆の全体に一つの基底を選ぶと非自由な有限射影加群が扱えないため、
各開集合で独立に基底を取り、引き戻した被覆で等号を検出する。
-/

noncomputable section
universe u
namespace SHIGURE.Transport

open CategoryTheory TensorProduct TensorRealization CoefficientDescent

section Local

variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- 定理14.2 の局所座標を付録 B の主開被覆から取り出す。零環の場合も基底を選べる。 -/
theorem tensorChart_cover (hM : FiniteLocallyFree R M) :
    ∃ c : Finset R, Ideal.span (c : Set R) = ⊤ ∧
      ∀ r ∈ c, ∃ n : ℕ, Nonempty
        (Localization.Away r ⊗[R] M ≃ₗ[Localization.Away r] (Fin n → Localization.Away r)) := by
  obtain ⟨c, hc, h⟩ := hM
  refine ⟨c, hc, fun r hr => ?_⟩
  letI := (h ⟨r, hr⟩).1
  letI := (h ⟨r, hr⟩).2
  let b := Module.Free.chooseBasis (Localization.Away r) (LocalizedModule (Submonoid.powers r) M)
  let e := (LocalizedModule.equivTensorProduct (Submonoid.powers r) M).symm
  exact ⟨_, ⟨e.trans (b.reindex (Fintype.equivFin _)).equivFun⟩⟩

/-- 定理14.2 の局所比較式の貼り合わせ。係数変更後の任意の線形写像を
全ての自由座標で検査できる。逆向きでは主開被覆の逆像だけを用いる。 -/
theorem tensorChart_glue_iff (hM : FiniteLocallyFree R M)
    (F : S ⊗[R] M →ₗ[S] S ⊗[R] M) :
    F = LinearMap.id ↔
      ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
        [Algebra S B] [IsScalarTower R S B] [Algebra A B] [IsScalarTower R A B]
        (n : ℕ) (e : A ⊗[R] M ≃ₗ[A] (Fin n → A)) (s : S) (x : M),
        tensorChart B e (scalarTower (k := R) ((1 : B) ⊗ₜ[S] F (s ⊗ₜ[R] x))) =
          fun i => algebraMap A B (e ((1 : A) ⊗ₜ[R] x) i) * algebraMap S B s := by
  constructor
  · rintro rfl A B _ _ _ _ _ _ _ _ n e s x
    rw [LinearMap.id_apply, scalarTower_tmul, Algebra.smul_def, mul_one, tensorChart_tmul]
  intro localEq
  obtain ⟨c, hc, frames⟩ := tensorChart_cover hM
  have span : Ideal.span ((algebraMap R S) '' (c : Set R)) = ⊤ := by
    rw [← Ideal.map_span, hc, Ideal.map_top]
  apply AlgebraTensorModule.ext
  intro s x
  apply Module.eq_of_isLocalized_span _ span
    (fun t => Localization.Away t.val ⊗[S] (S ⊗[R] M))
    (fun t => TensorProduct.mk S (Localization.Away t.val) (S ⊗[R] M) 1)
  rintro ⟨_, r, hr, rfl⟩
  obtain ⟨n, ⟨e⟩⟩ := frames r hr
  let A := Localization.Away r
  let B := Localization.Away (algebraMap R S r)
  haveI : IsScalarTower R S B := inferInstance
  haveI : IsLocalization.Away ((Algebra.ofId R S) r) B := by
    change IsLocalization.Away (algebraMap R S r) (Localization.Away (algebraMap R S r))
    infer_instance
  let g : A →ₐ[R] B := IsLocalization.Away.mapₐ A B (Algebra.ofId R S) r
  letI : Algebra A B := g.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  change (1 : B) ⊗ₜ[S] F (s ⊗ₜ[R] x) = (1 : B) ⊗ₜ[S] (s ⊗ₜ[R] x)
  apply (scalarTower (k := R) (R := S) (S := B) (M := M)).injective
  apply (tensorChart B e).injective
  rw [localEq A B n e s x, scalarTower_tmul, Algebra.smul_def, mul_one, tensorChart_tmul]

end Local

section Models

open SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {P Q : Presentation k} {R S : CommAlgCat.{u} k}

/-- 設定7.1 のテンソルモデルの等号による移送を一つの担体で計算する補題。 -/
private theorem tensorModel_eqToHom {X Y : Models P S} (h : X = Y) (s : P.signature.SortType) :
    (eqToHom h).hom.onSort s =
      (eqToHom (congrArg (fun Z : Models P S => Z.obj.carrier s) h)).hom := by
  cases h
  rfl

/-- 定理14.2 の自然同型の担体成分。両経路で第4章の同じ拡大加群を得る。 -/
theorem tensor_interchange_onSort (u : SemanticChanges.TensorTheory.Interpretation P Q) (b : R ⟶ S)
    (X : Models Q R) (s : P.signature.SortType) :
    letI : Algebra R S := b.hom.toRingHom.toAlgebra
    ((eqToIso (model_coefficient_square u b)).hom.app X).hom.onSort s =
      (LinearMap.id : S ⊗[R] X.obj.carrier (u.onSort s) →ₗ[S] S ⊗[R] X.obj.carrier (u.onSort s)) := by
  letI : Algebra R S := b.hom.toRingHom.toAlgebra
  rw [eqToIso.hom, eqToHom_app, tensorModel_eqToHom]
  rfl

/-- 定理14.2 の大域的な自然同型は、有限局所自由な各 sort で局所比較を貼り合わせた
唯一の写像を与える。基底は自由化ごとに任意で、係数環射の平坦性は不要。 -/
theorem tensor_interchange_glue_iff (u : SemanticChanges.TensorTheory.Interpretation P Q) (b : R ⟶ S)
    (X : Models Q R) (s : P.signature.SortType)
    (h : FiniteLocallyFree R (X.obj.carrier (u.onSort s))) :
    letI : Algebra R S := b.hom.toRingHom.toAlgebra
    let M := X.obj.carrier (u.onSort s)
    ∀ F : S ⊗[R] M →ₗ[S] S ⊗[R] M,
      F = ((eqToIso (model_coefficient_square u b)).hom.app X).hom.onSort s ↔
        ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
          [Algebra S B] [IsScalarTower R S B] [Algebra A B] [IsScalarTower R A B]
          (n : ℕ) (e : A ⊗[R] M ≃ₗ[A] (Fin n → A)) (t : S) (x : M),
          tensorChart B e (scalarTower (k := R) ((1 : B) ⊗ₜ[S] F (t ⊗ₜ[R] x))) =
            fun i => algebraMap A B (e ((1 : A) ⊗ₜ[R] x) i) * algebraMap S B t := by
  letI : Algebra R S := b.hom.toRingHom.toAlgebra
  intro M F
  rw [tensor_interchange_onSort]
  exact tensorChart_glue_iff h F

end Models

end SHIGURE.Transport
