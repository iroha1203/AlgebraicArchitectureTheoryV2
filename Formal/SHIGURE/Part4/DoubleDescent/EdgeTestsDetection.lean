import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsCoherence
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsReflect

/-! # Checking remaining equations on the chosen cover in Theorem 10.6

## Implementation notes

The middle vertex is shared by the two consecutive edges. In
particular the choice of exchange for its two occurrences is the
same. Faithfulness on the diagonal and triple categories tests the
two equations separately.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {U : Type a} [Category.{b} U] {T : Type c} [Category.{d} T]
  {p q : C ⥤ D}
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {T' : Type c'} [Category.{d'} T'] {p' q' : C' ⥤ D'}
  {U' : Type a'} [Category.{b'} U']
  {F : C ⥤ C'} {G : D ⥤ D'}
  (A : Change p q p' q' F G) (L : Tests p q U T) (M : Tests p' q' U' T')

/-- Unit and composition coherence of the fixed exchanges. -/
structure Tests.Exchange (J : U ⥤ U') (R : T ⥤ T') where
  /-- Common comparison on the diagonal. -/
  vertex : F ⋙ M.vertex ≅ L.vertex ⋙ J
  /-- Comparison at the initial vertex of a triple. -/
  start : F ⋙ M.start ≅ L.start ⋙ R
  /-- Comparison at its intermediate vertex. -/
  middle : F ⋙ M.middle ≅ L.middle ⋙ R
  /-- Comparison at its final vertex. -/
  last : F ⋙ M.last ≅ L.last ⋙ R
  /-- Exchange with the diagonal. -/
  diag : Edge.Exchange A L.diag M.diag vertex vertex
  /-- Exchange with the first projection of the triple. -/
  first : Edge.Exchange A L.first M.first start middle
  /-- Exchange with the second projection. -/
  second : Edge.Exchange A L.second M.second middle last
  /-- Exchange with the direct projection. -/
  outer : Edge.Exchange A L.outer M.outer start last

variable {A L M} {J : U ⥤ U'} {R : T ⥤ T'}

/-- In Theorem 10.6 a reconstructed transition obeys the two equations
exactly when its restrictions do. -/
theorem Tests.Exchange.detect (W : Tests.Exchange A L M J R)
    [J.Faithful] [R.Faithful] (X : Data p q) :
    L.valid X ↔ M.valid (A.move X) :=
  and_congr
    (Tests.unit_iff J (W.vertex.app X.obj) _ _ (W.diag.square X))
    (Tests.triple_iff R (W.start.app X.obj) (W.middle.app X.obj) (W.last.app X.obj)
      _ _ _ _ _ _ (W.first.square X) (W.second.square X) (W.outer.square X))

end SHIGURE.Transition
