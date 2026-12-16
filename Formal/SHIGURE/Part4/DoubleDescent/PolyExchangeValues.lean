import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeInputs

/-! # The polynomial operation in the exchange of Definition 10.4

## Implementation notes

Separate the natural map from the certificate of its degree. The
certificates are propositions. The map itself requires the actual
coproduct comparison and equality on all test schemes.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
universe u v w t
variable {S T : Scheme.{u}} (f : T ⟶ S)
open SheafNaturalMap

/-- The map used by Chapter 7 for either kind of pulled operation. -/
def pullOperation {I : Type u} (E : I → S.Modules) (Γ : List I)
    {O : S.Modules} (a : SheafNaturalMap (polynomialInputModule E Γ) O) :
    SheafNaturalMap (polynomialInputModule (fun i => (Scheme.Modules.pullback f).obj (E i)) Γ)
      ((Scheme.Modules.pullback f).obj O) :=
  (ofModuleHom (PreservesCoproduct.iso (Scheme.Modules.pullback f)
    (fun p : (Σ i, Var Γ i) => E p.1)).inv).comp (a.pullback f)

/-- Association for precomposition on the two sides of the input comparison. -/
private theorem precomp_twice {A B D O : T.Modules} (m : A ⟶ B) (n : B ⟶ D)
    (a : SheafNaturalMap D O) :
    (ofModuleHom m).comp ((ofModuleHom n).comp a) = (ofModuleHom (m ≫ n)).comp a := by
  rw [ofModuleHom_comp]
  rfl

/-- Pulling the operation back before or after reading it on a subprofile
gives the same operation, on all tests and for all inputs. -/
theorem read_pull {I J : Type u} (g : I → J) (E : J → S.Modules)
    {Γ : List I} {Δ : List J} (h : Γ.map g = Δ) {O : S.Modules}
    (a : SheafNaturalMap (polynomialInputModule E Δ) O) :
    (ofModuleHom (atInputs g (fun j => (Scheme.Modules.pullback f).obj (E j)) h).hom).comp
      (pullOperation f E Δ a) =
    pullOperation f (fun i => E (g i)) Γ ((ofModuleHom (atInputs g E h).hom).comp a) := by
  unfold pullOperation
  rw [comp_pullback, ofModuleHom_pullback, precomp_twice, precomp_twice, atInputs_pull]

end SHIGURE.PolyBridge
