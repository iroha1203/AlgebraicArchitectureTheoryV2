import Formal.SHIGURE.Part5.Transport.TensorNamed

/-!
# 定理14.2　指定定義域の交換同型の成分

## Implementation notes

図式の各対象で係数変更の条件を確認する。任意の図式での交換同型を一点図式に
制限して成分を取り出すと、以後の係数変更の条件も各段で扱える。等号による
移送が関わるときは、図式の射を担体で計算し、部分操作の入力の型を保つ。
-/

open CategoryTheory
open scoped TensorProduct
universe u v w
noncomputable section
namespace SHIGURE.Transport
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {S T : Signature.{u}}

/-- 定理14.2 の交換同型の成分。一点図式への適用で、単射性を一つの対象で扱える。 -/
def tensorNamedAt (i : SpecifiedDomainSubstitution k S T) (A : Diagrams k T)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) :
    (show Diagrams R S from extendTensorAt R (domainStructure i A) (tensor_named_injective i A h)) ≅
      (domainPullback (i.mapScalars (algebraMap k R))).obj (extendTensorAt R A h) :=
  (tensorNamedIso i ((Functor.const (Discrete Unit)).obj A) (fun _ => h)).app ⟨()⟩

/-- 任意の対象で `tensorNamedAt` を計算する。両側の入力・値は同じ担体上にある。 -/
theorem tensorNamedAt_onSort (i : SpecifiedDomainSubstitution k S T) (A : Diagrams k T)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) (s : S.SortType) :
    ((tensorNamedAt i A h).hom.val s).hom =
      (LinearMap.id : R ⊗[k] A.carrier (i.onSort s) →ₗ[R] R ⊗[k] A.carrier (i.onSort s)) :=
  tensorNamedIso_onSort i ((Functor.const (Discrete Unit)).obj A) (fun _ => h) ⟨()⟩ s

/-- 任意の図式に対する交換同型は、その対象だけで計算した比較と一致する。 -/
theorem tensorNamedIso_app {C : Type v} [Category.{w} C]
    (i : SpecifiedDomainSubstitution k S T) (F : C ⥤ Diagrams k T)
    (h : ∀ X p, Function.Injective (((F.obj X).dom p).subtype.baseChange R)) (X : C) :
    (tensorNamedIso i F h).app X = tensorNamedAt i (F.obj X) (h X) := by
  apply Iso.ext
  apply TensorDomainStructure.hom_ext
  intro s
  exact (tensorNamedIso_onSort i F h X s).trans (tensorNamedAt_onSort i (F.obj X) (h X) s).symm

/-- 名前対応の構造の等号による移送は、各 sort の担体の等号による移送を与える。 -/
theorem tensor_transport_sort {A B : Diagrams k S} (e : A = B) (s : S.SortType) :
    ((eqToHom e).val s).hom =
      (eqToHom (congrArg (fun X : Diagrams k S => X.carrier s) e)).hom := by
  cases e
  rfl

/-- 図式の射の合成の計算則。係数比較の可換性を加群の写像の等式に帰着させる。 -/
theorem tensor_comp_sort {A B C : Diagrams k S} (f : A ⟶ B) (g : B ⟶ C) (s : S.SortType) :
    ((f ≫ g).val s).hom = ((g.val s).hom).comp ((f.val s).hom) := rfl

/-- 解釈は各担体の写像の添字を取り替える。係数比較の前後を同じ写像で計算する。 -/
theorem tensor_pull_sort (i : SpecifiedDomainSubstitution k S T)
    {A B : Diagrams k T} (f : A ⟶ B) (s : S.SortType) :
    (((domainPullback i).map f).val s).hom = (f.val (i.onSort s)).hom := rfl

/-- 定義域の同じ二つの表示に対する係数変更の一致。単射性の導出は異なってよい。 -/
theorem tensor_extend_congr {A B : Diagrams k S} (e : A = B)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((B.dom p).subtype.baseChange R)) :
    (show Diagrams R S from extendTensorAt R A h) = extendTensorAt R B g := by
  subst B
  rfl

/-- 理論の等号による比較を係数変更しても、変更後の構造の等号による移送を得る。 -/
theorem tensor_map_transport {A B : Diagrams k S} (e : A = B)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (g : ∀ p, Function.Injective ((B.dom p).subtype.baseChange R)) :
    extendTensorMapAt h g (eqToHom e) = eqToHom (tensor_extend_congr e h g) := by
  subst B
  apply TensorDomainStructure.hom_ext
  intro s
  rw [extendTensorMapAt_onSort]
  exact LinearMap.baseChange_id

/-- 名前対応の交換同型を指定部分加群を含む構造全体の等号で計算する。 -/
theorem tensorNamedAt_hom (i : SpecifiedDomainSubstitution k S T) (A : Diagrams k T)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) :
    (tensorNamedAt i A h).hom =
      eqToHom (show (show Diagrams R S from extendTensorAt R (domainStructure i A)
        (tensor_named_injective i A h)) = _ from tensor_named_square i A h) := by
  apply TensorDomainStructure.hom_ext
  intro s
  rw [tensorNamedAt_onSort, tensor_transport_sort]
  rfl

omit [CommRing k] in
/-- 二つの指定名前対応は、全域プログラムと二種類の名前だけで決まる。 -/
theorem tensor_subst_ext {i j : SpecifiedDomainSubstitution k S T}
    (ht : i.toSubstitution = j.toSubstitution) (hr : i.relation = j.relation)
    (hp : i.partialOp = j.partialOp) : i = j := by
  cases i
  cases j
  cases ht
  cases hr
  cases hp
  rfl

end SHIGURE.Transport
