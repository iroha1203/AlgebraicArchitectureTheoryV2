import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCoreEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStrictHomFiber

/-! # 第7章定理7.6。厳密固定した集合モデルの恒等比較 -/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory

/-- 定理7.6。両端が所定の等号による移送なら、可換式は状態射の一致を与える。 -/
private theorem comma_eq_of_identity_pair {C E : Type*} [Category* C] [Category* E]
    {F : E ⥤ C} {X Y : Comma (𝟭 C) F} (g : X ⟶ Y)
    (a : X.left = Y.left) (b : X.right = Y.right)
    (l : g.left = eqToHom a) (r : g.right = eqToHom b) : X = Y := by
  rcases X with ⟨A, B, f⟩
  rcases Y with ⟨A', B', f'⟩
  change A = A' at a
  change B = B' at b
  subst A' B'
  have sq := g.w
  rw [l, r, eqToHom_refl, eqToHom_refl, Functor.map_id, Functor.map_id,
    Category.id_comp, Category.comp_id] at sq
  change f' = f at sq
  subst f'
  rfl

/-- 定理7.6。両端を恒等に固定した比較は混合解釈全体の等号を与える。 -/
theorem strictEndpointFiber_eq_of_identity_pair {K : Signature.{u}} {P Q : ClosedFixedTheory K}
    (f : P ⟶ Q) (D : Structure K) {A : P.fixedModels D} {B : Q.fixedModels D}
    (X Y : StrictEndpointFiber f D A B) (g : X.val ⟶ Y.val)
    (l : readSourceMap f D g = eqToHom (X.property.1.trans Y.property.1.symm))
    (r : readTargetMap f D g = eqToHom (X.property.2.trans Y.property.2.symm)) :
    X = Y := by
  apply Subtype.ext
  apply (comparisonCommaObjectEquiv f D).injective
  exact comma_eq_of_identity_pair ((comparisonFunctor f D).map g)
    (X.property.1.trans Y.property.1.symm) (X.property.2.trans Y.property.2.symm) l r

end SHIGURE.SemanticChanges.LiteralMixed
