import Formal.SHIGURE.Part5.Transport.CompleteModeFamily
import Formal.SHIGURE.Part5.Transport.ModeFixedCopying
import Formal.SHIGURE.Part5.Transport.ModeFixedPolynomial
import Formal.SHIGURE.Part5.Transport.ModeFixedTensor
import Formal.SHIGURE.Part5.Transport.ModeFixedDomain

/-!
# 系14.10a　複製・多項式・テンソル実現での条件付き解族

## Implementation notes

各方式の原始名に沿う引き戻しから構成した `transport` を直接、
第8章の許容記録が定める意味射と組み合わせる。固定端点は始域・終域の
いずれでもよい。テスト上での指定に加えて係数担体を固定する場合には、
方式固有の係数関手を用いた `fixedTransport` を同じ解族関手に適用する。
テンソルでは全域式に加えて関係と定義域の部分加群を持つ場合も扱う。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
open SHIGURE.Transport.Exact
universe u v w z i h g m
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Coordinates

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R) {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {I : Type i} {K : I → Type i} {J : Type h} [Category.{g} J]
    (r : J ⥤ Exact.Base K) {b b' : J} {E E' : Type m}

section Copying
variable (s : ∀ a, Probe.Labels (r.obj a).lang) (X : Scheme.{i}) (U : (Over X)ᵒᵖ)

/-- 系14.10a の複製方式。局所分裂モデルの相対テストで指定した事実を保つ。 -/
theorem copying_equivalent (e : b ≅ b')
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid ((CopyingTest.row r s X U).projection.Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid ((CopyingTest.row r s X U).projection.Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ (CopyingTest.transport r s X U e) p a t l j V).IsEquivalence :=
  C.family_equivalent H Q hQ (CopyingTest.row r s X U) e
    (fun x => (CopyingTest.row r s X U).canonical x.val ((CopyingTest.row r s X U).atSource e x)) Φ p a t l j V

/-- 系14.10a の複製方式で係数の層全体を固定する場合。 -/
theorem fixed_copying_equivalent (N : I → Copying.ZariskiSheaf X) (e : b ≅ b')
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid
      (((CopyingTest.row r s X U).fixedProjection (CopyingTest.coefficients r X) N).Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid
      (((CopyingTest.row r s X U).fixedProjection (CopyingTest.coefficients r X) N).Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ (CopyingTest.fixedTransport r s X U N e) p a t l j V).IsEquivalence :=
  C.equivalent H Q hQ Φ _ p a t l j V

end Copying

section Polynomial
variable [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Rel]
    [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Partial]
    {X : Scheme.{i}} (Y : Scheme.{i}) (q : Y ⟶ X)

/-- 系14.10a の多項式方式。任意のテストを指定した有限局所自由モデルを使う。 -/
theorem polynomial_equivalent (e : b ≅ b')
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid ((PolynomialTest.row r Y q).projection.Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid ((PolynomialTest.row r Y q).projection.Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ (PolynomialTest.transport r Y q e) p a t l j V).IsEquivalence :=
  C.family_equivalent H Q hQ (PolynomialTest.row r Y q) e
    (fun x => (PolynomialTest.row r Y q).canonical x.val ((PolynomialTest.row r Y q).atSource e x)) Φ p a t l j V

/-- 系14.10a の多項式方式で係数加群層上の射を恒等とする場合。 -/
theorem fixed_polynomial_equivalent (N : I → X.Modules) (e : b ≅ b')
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid
      (((PolynomialTest.row r Y q).fixedProjection (PolynomialTest.coefficients r X) N).Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid
      (((PolynomialTest.row r Y q).fixedProjection (PolynomialTest.coefficients r X) N).Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ (PolynomialTest.fixedTransport r X Y q N e) p a t l j V).IsEquivalence :=
  C.equivalent H Q hQ Φ _ p a t l j V

end Polynomial

variable {k : Type i} [CommRing k]

section Tensor
variable (L : ∀ a, TensorTest.Equations k (r.obj a).lang.P.signature)
    (d : TensorTest.PresentationData r L) (B : CommAlgCat.{i} k)

/-- 系14.10a のテンソル方式。正の Law とテンソル式を同時に満たす実現を使う。 -/
theorem tensor_equivalent (e : b ≅ b')
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid ((TensorTest.row r L d B).projection.Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid ((TensorTest.row r L d B).projection.Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ (TensorTest.transport r L d B e) p a t l j V).IsEquivalence :=
  C.family_equivalent H Q hQ (TensorTest.row r L d B) e
    (fun x => (TensorTest.row r L d B).canonical x.val ((TensorTest.row r L d B).atSource e x)) Φ p a t l j V

/-- 系14.10a のテンソル方式で係数代数上の加群を固定する場合。 -/
theorem fixed_tensor_equivalent (N : I → ModuleCat.{i} B) (e : b ≅ b')
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid
      (((TensorTest.row r L d B).fixedProjection (TensorTest.coefficients r L d B) N).Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid
      (((TensorTest.row r L d B).fixedProjection (TensorTest.coefficients r L d B) N).Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ (TensorTest.fixedTransport r L d B N e) p a t l j V).IsEquivalence :=
  C.equivalent H Q hQ Φ _ p a t l j V

end Tensor

section Domain
variable (L : ∀ a, TensorTest.Equations k (DomainTest.core (r.obj a).lang.P.signature))
    (d : DomainTest.PresentationData r L)

/-- 系14.10a のテンソル方式で関係と定義域を部分加群で指定した場合。 -/
theorem domain_equivalent (e : b ≅ b')
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid ((DomainTest.row r L d).projection.Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid ((DomainTest.row r L d).projection.Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ (DomainTest.transport r L d e) p a t l j V).IsEquivalence :=
  C.family_equivalent H Q hQ (DomainTest.row r L d) e
    (fun x => (DomainTest.row r L d).canonical x.val ((DomainTest.row r L d).atSource e x)) Φ p a t l j V

/-- 系14.10a の指定定義域付きテンソル実現で元の係数加群を固定する場合。 -/
theorem fixed_domain_equivalent (N : I → ModuleCat.{i} k) (e : b ≅ b')
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid
      (((DomainTest.row r L d).fixedProjection (DomainTest.coefficients r L d) N).Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid
      (((DomainTest.row r L d).fixedProjection (DomainTest.coefficients r L d) N).Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ (DomainTest.fixedTransport r L d N e) p a t l j V).IsEquivalence :=
  C.equivalent H Q hQ Φ _ p a t l j V

end Domain
end SHIGURE.Transport.Solution.Complete.Coordinates
