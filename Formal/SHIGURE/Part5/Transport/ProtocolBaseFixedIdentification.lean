import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixedRoutes

/-!
# 構成14.10b　固定同定の各頂点での交換式

## Implementation notes

同定を保った二経路の作用を、固定部分の頂点で元の同定の像に帰着する。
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

/-- 構成14.10b で追加した固定同定の交換式を各指定頂点で計算する。 -/
theorem fixed_identification_square (x : d.WithFixed p a (b ⋙ paths j) s Z) (t : K) :
    ((fixedAcross F η j d r hr p a b s Z).obj x).iso.hom.left.app t =
      ((fixedDown F η j d r hr p a b s Z).obj x).iso.hom.left.app t := by
  let y := (d.fixedSolutions j p a b s Z).obj x
  let z := (fixedSolutions F η d r hr p a (b ⋙ paths j) s Z).obj x
  have hy := fixed_identification F η (d.keep j) (regions F j d r)
    (regions_map F η j d r hr) p ((select j O).core.obj a) b s Z y t
  have hz := (target F Q d r).fixed_identification j p ((models F O).core.obj a) b s
    ((models F (b ⋙ paths j ⋙ O)).obj Z) z t
  refine eq_of_heq (hy.trans (HEq.trans ?_ hz.symm))
  cases s <;> exact heq_of_eq ((congrArg F.map
    (eq_of_heq (d.fixed_identification j p a b _ Z x t))).trans
    (eq_of_heq (fixed_identification F η d r hr p a (b ⋙ paths j) _ Z x t)).symm)

end SHIGURE.Transport.Execution.Marked.Change
