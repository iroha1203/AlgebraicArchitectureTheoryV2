import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixedIdentification

/-!
# 構成14.10b　固定同定と全ての比較に対する交換式

## Implementation notes

固定部分の頂点で得た等式から観測付き図式の同型そのものの一致を得る。
-/


open CategoryTheory
universe u v w m v' w'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)
    {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
    (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo (η.app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))
    {K : Type v'} [Category.{w'} K] (b : K ⥤ Paths U) (s : EndpointChoice)
    (Z : Over (b ⋙ paths j ⋙ O))

/-- 二経路の固定同定は観測付き図式の同型として一致する。 -/
theorem fixed_iso_square (x : d.WithFixed p a (b ⋙ paths j) s Z) :
    ((fixedAcross F η j d r hr p a b s Z).obj x).iso =
      ((fixedDown F η j d r hr p a b s Z).obj x).iso := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  exact funext (fixed_identification_square F η j d r hr p a b s Z x)

/-- 固定同定を保つ比較射は補助記録を含む全節で交換する。 -/
theorem fixed_arrows {x y : d.WithFixed p a (b ⋙ paths j) s Z} (f : x ⟶ y) :
    ((fixedAcross F η j d r hr p a b s Z).map f).fst.fst.fst.hom =
      ((fixedDown F η j d r hr p a b s Z).map f).fst.fst.fst.hom :=
  arrows F η j d r hr p a f.fst

end SHIGURE.Transport.Execution.Marked.Change
