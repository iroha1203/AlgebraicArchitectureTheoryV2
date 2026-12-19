import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixed

/-!
# 構成14.10b　固定同定を持つ許容記録の二経路

## Implementation notes

解族を構成する前の許容記録に対しても固定同定を比較する。
この段階では評価位置、値条件の保存、解の固定端を選ぶ必要がない。
観測付き固定対象への同定は、任意の指定頂点で比較できる。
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
    {K : Type v'} [Category.{w'} K] (b : K ⥤ Paths U) (s : EndpointChoice)

/-- 辺を忘れても固定部分の同定は各成分で変わらない。 -/
theorem fixed_keep_app (Z : Over (b ⋙ paths j ⋙ O)) (x : Fixed O P s (b ⋙ paths j) Z)
    (t : K) :
    HEq (((Marked.fixed j b s O P Z).obj x).iso.hom.left.app t) (x.iso.hom.left.app t) := by
  rw [Marked.fixed_app]
  cases s <;> exact heq_of_eq (Category.id_comp _)

variable (X : Paths V ⥤ C) (Z : Over (b ⋙ paths j ⋙ X))

/-- 指定部分のある許容記録を制限してから係数変更する。 -/
def recordsAcross : Fixed X P s (b ⋙ paths j) Z ⥤
    Fixed (paths j ⋙ X ⋙ F) Q s b ((models F (b ⋙ paths j ⋙ X)).obj Z) :=
  Marked.fixed j b s X P Z ⋙ fixed F η (paths j ⋙ X) b s Z

/-- 指定部分のある許容記録を係数変更してから制限する。 -/
def recordsDown : Fixed X P s (b ⋙ paths j) Z ⥤
    Fixed (paths j ⋙ X ⋙ F) Q s b ((models F (b ⋙ paths j ⋙ X)).obj Z) :=
  fixed F η X (b ⋙ paths j) s Z ⋙
    Marked.fixed j b s (X ⋙ F) Q ((models F (b ⋙ paths j ⋙ X)).obj Z)

/-- 構成14.10b の許容記録に付けた固定同定は、観測付きの同型として交換する。 -/
theorem records_iso_square (x : Fixed X P s (b ⋙ paths j) Z) :
    ((recordsAcross F η j b s X Z).obj x).iso = ((recordsDown F η j b s X Z).obj x).iso := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext t
  have hy := fixed_app F η (paths j ⋙ X) b s Z ((Marked.fixed j b s X P Z).obj x) t
  have hz := fixed_keep_app (O := X ⋙ F) (P := Q) j b s ((models F (b ⋙ paths j ⋙ X)).obj Z)
    ((fixed F η X (b ⋙ paths j) s Z).obj x) t
  refine eq_of_heq (hy.trans (HEq.trans ?_ hz.symm))
  cases s <;> exact heq_of_eq ((congrArg F.map
    (eq_of_heq (fixed_keep_app j b _ Z x t))).trans
    (eq_of_heq (fixed_app F η X (b ⋙ paths j) _ Z x t)).symm)

/-- 許容記録に付けた固定同定を保つ全ての比較射での交換式。 -/
theorem records_map_square {x y : Fixed X P s (b ⋙ paths j) Z} (f : x ⟶ y) :
    ((recordsAcross F η j b s X Z).map f).fst.hom =
      ((recordsDown F η j b s X Z).map f).fst.hom :=
  raw_map F η j f.fst.hom

end SHIGURE.Transport.Execution.Marked.Change
