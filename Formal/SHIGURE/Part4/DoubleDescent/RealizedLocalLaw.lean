import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalInput

/-! # Diagrams of Law models in Theorem 10.8

## Implementation notes

Use a separate index for the common family of Laws, so it need not
be a vertex of the diagram. The shape may be empty. Restrict the
given realization functor to the Law models and retain the two orders
of Theorem 10.6 on that full subcategory.
-/

noncomputable section
namespace SHIGURE.RealizedLocal.Input
open CategoryTheory Reconstruction
universe u v w t i j m
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {I : Type i} (D : Input I A B) (s : I)
attribute [local instance] equiv

/-- Impose the selected family of Laws at every object of the ambient category. -/
def lawful (J : Type m) :
    Input J (D.P s).FullSubcategory (D.Q s).FullSubcategory where
  R := TensorLaws.restrict D.R (D.P s) (D.Q s) (D.detect s)
  equiv := TensorLaws.restrict_isEquivalence _ _ _ _ (D.stable s)
  UC := checked _ _ (D.detect s) (D.stable s) D.UC
  CU := checked _ _ (D.detect s) (D.stable s) D.CU
  P _ X := D.P s X.obj
  Q _ X := D.Q s X.obj
  detect _ X := D.detect s X.obj
  stable _ {_ _} e := D.stable s ((D.Q s).ι.mapIso e)

/-- Forgetting the Law proof takes the comparison back to the original exchange. -/
theorem lawful_xi (J : Type m) (X : (D.Q s).FullSubcategory) :
    (D.P s).ι.mapIso (((D.lawful s J).xi).app X) = D.xi.app X.obj :=
  checked_xi (D.P s) (D.Q s) (D.detect s) (D.stable s) D.UC D.CU X

end SHIGURE.RealizedLocal.Input
