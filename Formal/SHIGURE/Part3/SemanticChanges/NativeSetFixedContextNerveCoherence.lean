import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetContextRowTransportCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryNerveTransport

/-! # The whole fixed Set nerve along nested supported contexts -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory Opposite

namespace StrictSetRowTransport

variable {J : Type j} [Category.{h} J]

/-- Every strict model-row morphism acts on the entire nerve, so the
identity and composite maps are inherited from the actual total functors. -/
def nerveRows (n : ℕ) : (Jᵒᵖ ⥤ Cat.{u,u+1}) ⥤ Cat where
  obj F := Cat.of (ChangeNerveGroupoid (TotalCategory F.toPseudoFunctor') n)
  map a := (changeNerveMap (total a) n).toCatHom
  map_id F := by
    apply Cat.ext
    change changeNerveMap (total (𝟙 F)) n = 𝟭 _
    exact congrArg (fun L => changeNerveMap L n) (total_id F)
  map_comp a b := by
    apply Cat.ext
    change changeNerveMap (total (a ≫ b)) n = changeNerveMap (total a) n ⋙ changeNerveMap (total b) n
    exact congrArg (fun L => changeNerveMap L n) (total_comp a b)

/-- Every simplex operation is natural with respect to full semantic
transport, including its identity, all composites and all comparisons. -/
def nerveRowsSimplex {m n : SimplexCategory} (θ : m ⟶ n) :
    nerveRows (J := J) n.len ⟶ nerveRows (J := J) m.len where
  app F := (changeNerveSimplexMap (TotalCategory F.toPseudoFunctor') θ).toCatHom
  naturality {F G} a := by
    apply Cat.ext
    exact changeNerveMap_simplex (total a) θ

end StrictSetRowTransport

namespace NativeSetFixedTheory.NamedContext

open SetTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J} (D : Structure K)

/-- All levels restrict along nested supported contexts with the same fixed
names, using their original model-row action. -/
def nerveRows (n : ℕ) : (NamedContext S K)ᵒᵖ ⥤ Cat :=
  modelRows D ⋙ StrictSetRowTransport.nerveRows n

/-- The strict supported context diagram commutes with every face and
degeneracy in every degree. -/
def nerveRowsSimplex {m n : SimplexCategory} (θ : m ⟶ n) :
    nerveRows (S := S) D n.len ⟶ nerveRows (S := S) D m.len :=
  Functor.whiskerLeft (modelRows D) (StrictSetRowTransport.nerveRowsSimplex θ)

end NativeSetFixedTheory.NamedContext

namespace NativeSetFixedTheory.Retained

open SetTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J} {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside) (D : Structure K)

/-- The coherent nested action uses the earlier actual pairwise restriction
on whole chains and all their comparisons. -/
theorem contextNerve_eq (n : ℕ) :
    ((NamedContext.nerveRows (S := S) D n).map (homOfLE R.namedInclusion).op).toFunctor =
      R.contextNerve D n :=
  congrArg (fun a => changeNerveMap (StrictSetRowTransport.total a) n) (R.restrictRow_eq D)

end NativeSetFixedTheory.Retained
end SHIGURE.SemanticChanges
