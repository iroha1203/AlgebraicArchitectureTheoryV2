import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalMarkedEndpointEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedProbeContext
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedPullbackTransport

/-! # Transport the original marked endpoint along a retained declaration context -/

universe u v w

noncomputable section
namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory DeclarationContext SemanticChanges
open PolynomialRealizations SheafContextFamilies

variable {C : Type v} [Groupoid.{w} C] {X : Scheme.{u}} {P : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]

/-- Equip each selected declaration context with its locally free model category for the restriction
functor of Corollary 8.9. -/
local instance retainedMarkedModeCategory (W : DeclarationContext P) :
    Category (LocallyFreePolynomialModels X (Selected.theory W)) :=
  LocallyFreePolynomialModels.category (X := X) (T := Selected.theory W)

variable {U V : DeclarationContext P} (inside : U ≤ V)
  (R : C ⥤ LocallyFreePolynomialModels X (Selected.theory V))
  (B : LocallyFreePolynomialModels X (Selected.theory V))
  (s : Selected.SortName U) (M : X.Modules)

local notation "kept" => SignatureNames.onSort (Selected.namesOfLE inside) s
local notation "small" => LocallyFreePolynomialModels.carrier (X := X) (T := Selected.theory U) s
local notation "large" => LocallyFreePolynomialModels.carrier (X := X) (T := Selected.theory V) kept
local notation "restrict" => contextRestrictionFunctor (X := X) inside

/-- Keep the module mark unchanged when context restriction retains its sort, enabling endpoint
transport in Corollary 8.9. -/
private abbrev retainSourceMark :
    EndpointFiber (R ⋙ large) M ⥤ EndpointFiber ((R ⋙ restrict) ⋙ small) M :=
  endpointFiberMap (F := R ⋙ large) (F' := (R ⋙ restrict) ⋙ small)
    (𝟭 C) (𝟭 X.Modules) (Iso.refl _) M M (Iso.refl _)

local notation "fullEndpoint" => markedSourceEndpoint R kept M
local notation "smallEndpoint" => markedSourceEndpoint (R ⋙ restrict) s M

/-- Use the actual context restriction on the displayed endpoint and keep
the same original source mark at its retained sort. -/
abbrev retainMarkedEndpoint :
    EndpointFiber fullEndpoint B ⥤ EndpointFiber smallEndpoint ((restrict).obj B) :=
  endpointFiberMap (F := fullEndpoint) (F' := smallEndpoint)
    (retainSourceMark inside R s M) restrict (Iso.refl _) B ((restrict).obj B) (Iso.refl _)

variable {L J k : Type u} [CommRing k]

/-- Actual declaration transport preserves the polynomial in the two
directions of the same fixed-endpoint identification. -/
theorem retainMarkedEndpoint_value
    (forward : L → EndpointScalarProbe M (B.str.carrier kept))
    (reverse : J → EndpointScalarProbe (B.str.carrier kept) M)
    (coeff : k →+* Γ(X, ⊤)) (polynomial : MvPolynomial (L ⊕ J) k)
    (x : EndpointFiber fullEndpoint B) :
    ((markedEndpointProbeEvaluation (R ⋙ restrict) s M ((restrict).obj B) forward reverse coeff polynomial).obj
      ((retainMarkedEndpoint inside R B s M).obj x)).as =
    ((markedEndpointProbeEvaluation R kept M B forward reverse coeff polynomial).obj x).as := by
  have same :
      markedEndpointCarrierIso (R ⋙ restrict) s M ((restrict).obj B)
        ((retainMarkedEndpoint inside R B s M).obj x) =
      markedEndpointCarrierIso R kept M B x := by
    change (Iso.refl _ ≪≫ x.fst.iso ≪≫ Iso.refl _).symm ≪≫
        (small).mapIso (Iso.refl _ ≪≫ (restrict).mapIso x.iso ≪≫ Iso.refl _) =
      x.fst.iso.symm ≪≫ (large).mapIso x.iso
    simp only [Iso.refl_trans, Iso.trans_refl, retainedEndpointCarrierIso inside x.iso s]
  exact congrArg (fun iso => endpointPolynomialProbeValue iso forward reverse coeff polynomial) same

/-- Restrict the actual endpoint while retaining the written subset value
and all original conditional comparisons. -/
noncomputable def retainMarkedConditionalFiber
    (forward : L → EndpointScalarProbe M (B.str.carrier kept))
    (reverse : J → EndpointScalarProbe (B.str.carrier kept) M)
    (coeff : k →+* Γ(X, ⊤)) (polynomial : MvPolynomial (L ⊕ J) k)
    (allowed : Set Γ(X, ⊤)) :
    EvaluatedFiber (markedEndpointProbeEvaluation R kept M B forward reverse coeff polynomial) allowed ⥤
      EvaluatedFiber (markedEndpointProbeEvaluation (R ⋙ restrict) s M ((restrict).obj B)
        forward reverse coeff polynomial) allowed :=
  evaluatedPullbackTransport
    (markedEndpointProbeEvaluation R kept M B forward reverse coeff polynomial)
    (markedEndpointProbeEvaluation (R ⋙ restrict) s M ((restrict).obj B) forward reverse coeff polynomial)
    allowed (retainMarkedEndpoint inside R B s M)
    (retainMarkedEndpoint_value inside R B s M forward reverse coeff polynomial)

end SHIGURE.ConstrainedChanges
