import Formal.SHIGURE.Part5.Transport.ProtocolBaseRoutes

/-!
# 構成14.10b　解族関手の交換同型

## Implementation notes

両経路での端点同定の一致を第一の引き戻しに使う。
第二の引き戻しの離散値の同型は恒等で、記録の全ての比較に対して自然性が従う。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)

open CategoryTheory.Limits
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
variable (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo (η.app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 構成14.10b の解族に対する辺の忘却と係数変更の交換同型。 -/
def interchange : across F η j d r hr p a ≅ down F η j d r hr p a :=
  NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso
      (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        rw [Iso.refl_hom,Iso.refl_hom,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
        apply Core.hom_ext
        exact (identification F η j d r hr p a x).symm))
      (Iso.refl _) (Subsingleton.elim _ _)) (by
    intro x y f
    apply CategoricalPullback.hom_ext _ (Subsingleton.elim _ _)
    apply CategoricalPullback.hom_ext _ (Subsingleton.elim _ _)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact ObjectProperty.hom_ext _ (arrows F η j d r hr p a f))

/-- 交換同型は実際の記録に恒等比較を与える。 -/
theorem interchange_record (x : d.Sol p a) :
    ((interchange F η j d r hr p a).hom.app x).fst.fst = 𝟙 _ := rfl

end SHIGURE.Transport.Execution.Marked.Change
