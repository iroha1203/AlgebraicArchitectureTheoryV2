import Formal.SHIGURE.Part5.Transport.RestrictionComparison
import Formal.SHIGURE.Part5.Transport.RestrictionRaw

/-!
# 構成14.10c　生の比較に使う翻訳の制限

## Implementation notes

Law による商を取る前の項を、第8章の宣言文脈が指定する支持とともに取り出す。
制限後の代表には同じ導出木を用い、共通の図式形に沿う理論の同定だけを施す。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open Restriction Intertwining PolynomialIndexedNativeComparisons
namespace Reduct
variable [Algebra k R] [Algebra k S] [Algebra k U]

variable {D : Input k} (C : Plan D)

/-- 元の翻訳で指定した項の族。 -/
def original : Terms D where
  term {i j} a v := interpretationAtShape (D.spec i) (D.spec j) D.shape (D.same i) (D.same j) v v
    (indexedOriginalRepresentative D.spec D.shape D.same D.original
      (fun i => (C.atIndex i).names) C.support a v)
  represents a v := congrArg (fun f => f.hom) (C.support.index_base a v)

/-- 共通の図式形における制限理論の読み替え。 -/
theorem chosen (i : D.Index) (v : D.shape.Vertex) :
    theory (smaller C) i v = contextSelectedPolynomialTheory
      ((C.atIndex i).names (originalVertexFromShape D.spec D.shape D.same i v)) :=
  let A := C.atIndex i
  supportedTheoryAtShape (D.spec i) A.names A.trees A.closed A.sorts A.totals A.quantities
    A.extra A.units D.shape (D.same i) v

/-- 頂点理論の同定に沿う代表の読み替え。 -/
def retype {A B A' B' : PolynomialTheory.{u}} (e : A = A') (d : B = B')
    (t : Interpretation A'.obj B'.obj) : Interpretation A.obj B.obj := by
  subst A' B'
  exact t

/-- 読み替えは商における対応する合成を表す。 -/
theorem retype_base {A B A' B' : PolynomialTheory.{u}} (e : A = A') (d : B = B')
    (t : Interpretation A'.obj B'.obj) :
    Theory.ofInterpretation (retype e d t) =
      (eqToHom e ≫ ObjectProperty.homMk (Theory.ofInterpretation t) ≫ eqToHom d.symm).hom := by
  subst A' B'
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  rfl

/-- 支持を満たす代表を実際に制限して得る項の族。 -/
def selected : Terms (smaller C) where
  term {i j} a v := retype (chosen C i v) (chosen C j v) (crossSelectedEquationInterpretation
    ((C.atIndex i).names (originalVertexFromShape D.spec D.shape D.same i v))
    ((C.atIndex j).names (originalVertexFromShape D.spec D.shape D.same j v))
    (C.support.supported.representative (⟨a,𝟙 (show Paths D.shape.Vertex from v)⟩ :
      (⟨i,v⟩ : D.Index × Paths D.shape.Vertex) ⟶ ⟨j,v⟩)).restrictedInterpretation)
  represents _ _ := retype_base _ _ _

end Reduct
end SHIGURE.Transport.Constraint
