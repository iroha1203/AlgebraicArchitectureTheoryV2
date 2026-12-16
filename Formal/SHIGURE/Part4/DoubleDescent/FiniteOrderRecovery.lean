import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderSystem
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderChain

/-! # Reconstruction in a prescribed order in Theorem 10.6

## Implementation notes

Take the preimage for just the first direction. Recursively recover
the resulting local family, then transport its identification back
through that first comparison. Taking an arbitrary preimage of the
whole restriction would erase the order of descent.
-/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder.System
open CategoryTheory Residual
universe w u v a b k
variable {A : Type a} [Category.{b} A] {State : Type w → Type k}
  (S : System.{w,u,v,a,b,k} A State) {I : Type w}

/-- Recover a marked global object by successively solving the chosen directions. -/
def recover : {J : Type w} → (s : State J) → Sequence J → (X : (S.diagram s).Local) →
    Reconstruction.Lift (S.restrict s) X
  | _, s, .done h, X => by
    letI := S.restrict_equiv s (.done h)
    exact Reconstruction.choose _ X
  | _, s, .next i tail, X => by
    let T := (S.step s i).extend (S.effective s i)
    letI : T.IsEquivalence := (S.step s i).extend_equiv (S.effective s i)
    let B := recover (S.remove s i) tail (T.objPreimage X)
    exact ⟨B.obj, (S.exchange s i).iso.app B.obj ≪≫
      T.mapIso B.localIso ≪≫ T.objObjPreimageIso X⟩

end SHIGURE.Transition.FiniteOrder.System
