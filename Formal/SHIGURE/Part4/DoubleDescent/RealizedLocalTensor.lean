import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalUnits
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsData

/-! # Partial tensor records in Definition 10.7 and Theorem 10.8

## Implementation notes

Keep the underlying tensor category common to all vertices. Passing to
one full subcategory of Law models would impose the same conditions
at both ends of every edge. Instead each vertex tests its own equations
and domain inclusions on their joint supports. The two reconstructions
therefore use the original marked tensor models of Theorem 10.6.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorSupport TensorBridge WholeContext.Presentation
  EvaluatedDescent PrimitiveLocal

universe u v w i j n
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
  {k : Type u} [CommRing k] (c : S ⟶ Spec (CommRingCat.of k))
  {J : Type i} {I : J → Type w} (L : ∀ x, I x → Written k P)
  (joint : ∀ x, SupportCover.Together K (fun a => (L x a).refs))

/-- The input to Theorem 10.8 for partial tensors. Joint support from
Setting 10.1 detects each written Law on the declaration and fppf grid. -/
def primitiveInput : RealizedLocal.Input J (Whole S U) (Double C K) where
  R := (coeffStage C K).restrict
  equiv := restrict_equiv C K
  UC := UC C K
  CU := CU C K
  P x := satisfies c (L x) U
  Q x := localLaws C K c (L x)
  detect x := laws_iff C K c (L x) (joint x)
  stable x {_ _} e := local_transport C K c (L x) e

/-- The exchange used on primitive records is the tensor comparison
of Theorem 10.6, including its chosen local identifications. -/
theorem primitiveInput_xi : (primitiveInput C K c L joint).xi = xi C K := rfl

include joint in
/-- Definition 10.7 for tensor diagrams with witnesses and scalar units.
The same fppf charts test the scalar sections and the supported Laws. -/
theorem primitiveUnits [Category.{j} J] {Λ : J → Type n} (g : ∀ x, Λ x → Γ(S, ⊤))
    (H : Tests J) :
    Local (DiagramDescent.diagrams J (coeffStage C K).restrict)
      (PrimitiveLocal.accepts H fun x A => satisfies c (L x) U A ∧ ∀ a, IsUnit (g x a))
      (PrimitiveLocal.accepts H fun x X => localLaws C K c (L x) X ∧
        ∀ a b, IsUnit ((C.f b).appTop (g x a))) :=
  ((primitiveInput C K c L joint).units C.f (fun p => ⟨C.idx p, C.covers p⟩) g).records H

end SHIGURE.TensorGrid
