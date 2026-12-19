import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixed

/-!
# 構成14.10b　固定同定付きの多項式解族

## Implementation notes

条件付き解族の二つの引き戻しに、指定された部分の線形同定を加える。
固定端の側と指定部分を取る側は独立に選ぶ。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable (j : L ⥤q V) (f : Y ⟶ X) (η : P ⟶ pull f ⋙ Q)
    (d : Bounds V) (e : Probe O P) (r : ∀ i : e.J, Set (Q.obj ((pull f).obj (O.obj i.val))))
    (hr : ∀ i : e.J, Set.MapsTo (η.app (O.obj i.val)) (e.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Model d O))
variable {K : Type w} [Category.{z} K] (b : K ⥤ Paths L) (i : K ⥤ Paths V) (s : EndpointChoice)

/-- 条件付き解の実際の記録と線形な比較を取り出す。 -/
def forget : Sol d e p a ⥤ Admitted d O P :=
  CategoryTheory.Limits.CategoricalPullback.π₁ _ _ ⋙ CategoryTheory.Limits.CategoricalPullback.π₁ _ _

/-- 部分図式の観測を保つ線形な同定を持つ解。 -/
abbrev WithFixed (D : Piece (i ⋙ O)) :=
  EndpointFiber (forget d e p a ⋙ diagram d i s O P) ⟨D⟩

/-- 辺を忘れるときに指定部分への同定も運ぶ。 -/
def fixedSolutions (D : Piece (b ⋙ paths j ⋙ O)) :
    WithFixed d e p a (b ⋙ paths j) s D ⥤
      WithFixed (d.keep j) (e.keep j) p ((selectModel j d O).core.obj a) b s D :=
  endpointFiberMap (F := forget d e p a ⋙ diagram d (b ⋙ paths j) s O P)
    (F' := forget (d.keep j) (e.keep j) p ((selectModel j d O).core.obj a) ⋙
      diagram (d.keep j) b s (paths j ⋙ O) P)
    (solutions j d e p a) (𝟭 _)
    (CategoryTheory.Functor.isoWhiskerLeft (forget d e p a) (diagramIso j d b s O P))
    ⟨D⟩ _ (Iso.refl _)

/-- 係数変更では指定部分とその同定にも逆像を取る。 -/
def baseFixedSolutions (D : Piece (i ⋙ O)) :
    WithFixed d e p a i s D ⥤
      WithFixed d (Change.target (pull f) Q e r) p ((pullModel f d O).core.obj a) i s
        ((Piece.change f (i ⋙ O)).obj D) :=
  endpointFiberMap (F := forget d e p a ⋙ diagram d i s O P)
    (F' := forget d (Change.target (pull f) Q e r) p ((pullModel f d O).core.obj a) ⋙
      diagram d i s (O ⋙ pull f) Q)
    (baseSolutions f η d e r hr p a) (Piece.change f (i ⋙ O)).core
    (CategoryTheory.Functor.isoWhiskerLeft (forget d e p a) (baseDiagramIso f η d i s O))
    ⟨D⟩ _ (Iso.refl _)

end SHIGURE.Transport.Execution.Marked.Poly
