import Formal.SHIGURE.Part5.Transport.GlobalChoices
import Formal.SHIGURE.Part5.Transport.GlobalCopying
import Formal.SHIGURE.Part5.Transport.GlobalPolynomial
import Formal.SHIGURE.Part5.Transport.CoordinateCopying
import Formal.SHIGURE.Part5.Transport.CoordinatePolynomial

/-!
# 構成14.4　値の層を指定した実現における担体の座標選び直し

## Implementation notes

指定した値の表示まで含む対象から、再添字づけ表示の担体だけを取り出す。
その座標の選択を複製では層の同型、多項式では加群層の同型から作り、
値対象全体における可換性を課した圏での比較に渡す。
-/

open CategoryTheory AlgebraicGeometry Opposite
open SHIGURE.Copying
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact
variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) {a b : J}

namespace CopyingTest

variable (l : ∀ a, Probe.Labels (r.obj a).lang) (X : Scheme.{u}) (U : (Over X)ᵒᵖ)
  (N : I → ZariskiSheaf X) (O : J ⥤ Tested I (atTest X))
  (s : O ⋙ Tested.probe I (atTest X) U = Row.specified (Probe.functor r l) N)

/-- 複製方式で、値の表示に依存して選んだ座標を適用する。 -/
def globalChoices (e : a ≅ b)
    (c : ∀ Z : ((globalMatch r l X).projection U N O s).Fiber a,
      Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff)
        ((row r l X U).renamed (coefficients r X) N e
          ((globalMatch r l X).original U N O s Z)).obj.carrier) :
    (globalMatch r l X).Choices U N O s e :=
  fun Z => move r l X U (b := b) _ (c Z)

end CopyingTest
namespace PolynomialTest

variable [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Rel]
  [∀ a, IsEmpty (r.obj a).lang.P.theory.signature.Partial]
  (X : Scheme.{u}) (U : Over X) (N : I → X.Modules)
  (O : J ⥤ Tested I (points X)) (s : O ⋙ Tested.probe I (points X) U = Row.specified r N)

/-- 多項式方式で、値の表示に依存して選んだ座標を適用する。 -/
def globalChoices (e : a ≅ b)
    (c : ∀ Z : ((globalMatch r X).projection U N O s).Fiber a,
      Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff)
        ((row r U.left U.hom).renamed (coefficients r X) N e
          ((globalMatch r X).original U N O s Z)).str.carrier) :
    (globalMatch r X).Choices U N O s e :=
  fun Z => move r U.left U.hom (b := b) _ (c Z)

end PolynomialTest
end SHIGURE.Transport.Exact
