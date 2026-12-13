import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingIsoHomTransportCoherence

/-! # Lifting the original native transport cells to the actual fixed total category -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory NativeCopyingTotalCellReadout

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
  {small : SharedNames D U K} {large : SharedNames D V K}
  {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {newData : SheafStructure K (Scheme.zariskiTopology.over S.unop)}

/-- The original native equality morphism fixes the prescribed names and
all shared state carriers. -/
theorem FixedHorizontal.of_eqToHom {A B : TotalCategory (D.copyingModels V S).toPseudoFunctor'}
    (same : A = B) : FixedHorizontal D large (eqToHom same) := by
  cases same
  exact FixedHorizontal.id D large A

/-- Lift an actual native natural isomorphism whose original components
are equality morphisms. Its components use the actual fixed isomorphism
and preserve both original inverse and forward maps. -/
def FixedTotal.liftNatIsoOfEquality
    {L M : FixedTotal D small data ⥤ FixedTotal D large newData}
    (e : L ⋙ FixedTotal.forget D large newData ≅ M ⋙ FixedTotal.forget D large newData)
    (transport : isoHomTransport e) : L ≅ M :=
  NatIso.ofComponents (fun X => FixedTotal.liftIso (A := L.obj X) (B := M.obj X) (e.app X) (by
    obtain ⟨p, hp⟩ := transport X
    change FixedHorizontal D large (e.hom.app X)
    rw [hp]
    exact FixedHorizontal.of_eqToHom D p))
    (by
      intro X Y f
      apply FixedTotal.hom_ext
      exact e.hom.naturality f)

/-- The lift has exactly the original ambient natural isomorphism. -/
theorem FixedTotal.liftNatIsoOfEquality_forget
    {L M : FixedTotal D small data ⥤ FixedTotal D large newData}
    (e : L ⋙ FixedTotal.forget D large newData ≅ M ⋙ FixedTotal.forget D large newData)
    (transport : isoHomTransport e) :
    Functor.isoWhiskerRight (FixedTotal.liftNatIsoOfEquality D e transport)
      (FixedTotal.forget D large newData) = e := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  rfl

/-- Equality of functors supplies the endpoint transports needed to lift the native comparisons of
Setting 7.1. -/
private theorem eqToIso_transport {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (same : F = G) : isoHomTransport (eqToIso same) :=
  NativeCopyingTotalCellReadout.isoHomTransport_eqToIso same

/-- Paste two commutative squares between fixed and native functors without reducing their implementations. -/
theorem FixedTotal.forgetComposite
    {X Y Z A B C : Type*} [Category* X] [Category* Y] [Category* Z]
    [Category* A] [Category* B] [Category* C]
    {F : X ⥤ Y} {G : Y ⥤ Z} {i : X ⥤ A} {j : Y ⥤ B} {k : Z ⥤ C}
    {b : A ⥤ B} {c : B ⥤ C} (h : F ⋙ j = i ⋙ b) (l : G ⋙ k = j ⋙ c) :
    (F ⋙ G) ⋙ k = i ⋙ (b ⋙ c) :=
  (congrArg (fun M => F ⋙ M) l).trans (congrArg (fun M => M ⋙ c) h)

/-- Lift the comparison of two exact underlying native transports,
retaining the canonical identifications with the two fixed functors. -/
def FixedTotal.liftNativeNatIso
    {L M : FixedTotal D small data ⥤ FixedTotal D large newData}
    {F G : TotalCategory (D.copyingModels U R).toPseudoFunctor' ⥤
      TotalCategory (D.copyingModels V S).toPseudoFunctor'}
    (left : L ⋙ FixedTotal.forget D large newData = FixedTotal.forget D small data ⋙ F)
    (right : M ⋙ FixedTotal.forget D large newData = FixedTotal.forget D small data ⋙ G)
    (e : F ≅ G) (transport : isoHomTransport e) : L ≅ M :=
  FixedTotal.liftNatIsoOfEquality D
    (eqToIso left ≪≫ Functor.isoWhiskerLeft (FixedTotal.forget D small data) e ≪≫ eqToIso right.symm)
    (isoHomTransport_trans (eqToIso_transport left)
      (isoHomTransport_trans (fun A => transport A.val) (eqToIso_transport right.symm)))

/-- Forgetting this lift is the original natural cell, with only the
given identification of the two whole native functors. -/
theorem FixedTotal.liftNativeNatIso_forget
    {L M : FixedTotal D small data ⥤ FixedTotal D large newData}
    {F G : TotalCategory (D.copyingModels U R).toPseudoFunctor' ⥤
      TotalCategory (D.copyingModels V S).toPseudoFunctor'}
    (left : L ⋙ FixedTotal.forget D large newData = FixedTotal.forget D small data ⋙ F)
    (right : M ⋙ FixedTotal.forget D large newData = FixedTotal.forget D small data ⋙ G)
    (e : F ≅ G) (transport : isoHomTransport e) :
    Functor.isoWhiskerRight (FixedTotal.liftNativeNatIso D left right e transport)
      (FixedTotal.forget D large newData) =
      eqToIso left ≪≫ Functor.isoWhiskerLeft (FixedTotal.forget D small data) e ≪≫ eqToIso right.symm :=
  FixedTotal.liftNatIsoOfEquality_forget D _ _

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
