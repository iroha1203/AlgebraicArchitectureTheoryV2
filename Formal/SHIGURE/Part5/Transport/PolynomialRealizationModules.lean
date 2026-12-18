import Formal.SHIGURE.Part2.Schemes.AffineQuasiCoherentFiber
import Formal.SHIGURE.Part5.Transport.PolynomialComparison

/-!
# 定理14.2　元の加群から多項式実現の担体を作る

## Implementation notes

元の有限局所自由加群とその多項式操作を第7章のアフィン表示で受け取る。
大域切断を取ると加群と線形写像が得られ、随伴の余単位が元の担体を復元する。
大域基底を仮定せず、各加群をスカラー拡大してから随伴層を取る。
全テストで Law を保つ第7章の引き戻しに対し、実現の比較がこの表示を保つことを示す。
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace SHIGURE.Transport
open PolynomialRealizations (LocallyFreePolynomialModels)
open PolynomialRealizations.LocallyFreePolynomialModels SchemeDescent

variable {k R : CommRingCat.{u}}

/-- 定理14.2の元の加群とその線形写像。アフィン表示から各 sort で取り出す。 -/
def polynomialModule (k : CommRingCat.{u}) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] (s : T.signature.SortType) :
    LocallyFreePolynomialModels (Spec k) T ⥤ ModuleCat.{u} k :=
  carrier s ⋙ moduleSpecΓFunctor (R := k)

/-- 有限局所自由性から準連接性を得て、元の加群の随伴層によって担体を復元する。 -/
def polynomialModuleIso (k : CommRingCat.{u}) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] (s : T.signature.SortType) :
    polynomialModule k T s ⋙ tilde.functor k ≅ carrier s := by
  let g := Functor.whiskerLeft (carrier (X := Spec k) (T := T) s)
    (Scheme.Modules.fromTildeΓNatTrans (R := k))
  haveI : IsIso g := by
    apply (NatTrans.isIso_iff_isIso_app g).mpr
    intro A
    change IsIso (A.str.carrier s).fromTildeΓ
    exact isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage k _).mp
      (A.2.property.1 s).1.quasiCoherent)
  exact asIso g

/-- 定理14.2の担体比較。元の加群のスカラー拡大を全ての線形射とともに識別する。 -/
def polynomialScalarExtension (b : k ⟶ R) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] (s : T.signature.SortType) :
    polynomialModule k T s ⋙ ModuleCat.extendScalars b.hom ⋙ tilde.functor R ≅
      pullbackFunctor (T := T) (Spec.map b) ⋙ carrier s :=
  Functor.isoWhiskerLeft (polynomialModule k T s) (tildePullbackIso b).symm ≪≫
    Functor.isoWhiskerRight (polynomialModuleIso k T s) (Scheme.Modules.pullback (Spec.map b))

/-- 定理14.2の元の加群からの実現。構造射に沿う比較はスカラー拡大による
担体の同定のもとで可換であり、再添字づけで選んだ元の加群の成分を保つ。 -/
theorem polynomial_realization_scalar {K D : Type u} [CommRing K] [CommRing D] [Algebra K D]
    {S T : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (i : Interpretation S T) (A : LocallyFreePolynomialModels (Spec (.of K)) T)
    (s : S.signature.SortType) :
    (polynomialScalarExtension (CommRingCat.ofHom (algebraMap K D)) S s).hom.app
        (A.interpretationPullback i) ≫ ((polynomialRing i (algebraMap K D)).hom.app A).onSort s =
      (polynomialScalarExtension (CommRingCat.ofHom (algebraMap K D)) T (i.onSort s)).hom.app A := by
  have h : ((polynomialRing i (algebraMap K D)).hom.app A).onSort s =
      𝟙 ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K D)))).obj
        (A.str.carrier (i.onSort s))) :=
    polynomial_interchange_sort i (Spec.map (CommRingCat.ofHom (algebraMap K D))) A s
  let m := (polynomialScalarExtension (CommRingCat.ofHom (algebraMap K D)) S s).hom.app
    (A.interpretationPullback i)
  exact (congrArg (fun g => m ≫ g) h).trans (Category.comp_id m)

end SHIGURE.Transport
