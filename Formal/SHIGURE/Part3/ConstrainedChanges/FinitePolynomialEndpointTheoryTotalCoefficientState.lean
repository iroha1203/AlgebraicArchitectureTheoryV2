import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointTheoryCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeAdmissibleRuleFamily

/-! # Coefficient transport of the original whole endpoint identification -/

universe u d hd c hc
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory Opposite PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialIndexedCoefficients FinitePolynomialCandidateBaseChange
  Pseudofunctor.CoGrothendieck

/-- A commuting state equation over the specified theory map identifies
the whole total arrow with the native arrow conjugated by the two vertical
endpoint comparisons. -/
private theorem normalizedTotalHom
    {J : Type d} [Category.{hd} J]
    (F : TheorySemantics.{d,hd,c,hc} J) {T W : J} (u : T ⟶ W)
    {X X' : F.obj ⟨op T⟩} {Y Y' : F.obj ⟨op W⟩}
    (e : X' ≅ X) (δ : Y ≅ Y')
    (state : X ⟶ (F.map u.op.toLoc).toFunctor.obj Y)
    (state' : X' ⟶ (F.map u.op.toLoc).toFunctor.obj Y')
    (comm : state' = e.hom ≫ state ≫ (F.map u.op.toLoc).toFunctor.map δ.hom) :
    (⟨u, state'⟩ : (ι F T).obj X' ⟶ (ι F W).obj Y') =
      (ι F T).map e.hom ≫
        (⟨u, state⟩ : (ι F T).obj X ⟶ (ι F W).obj Y) ≫ (ι F W).map δ.hom := by
  apply (cancel_epi ((ι F T).map e.inv)).1
  have square : e.inv ≫ state' = state ≫ (F.map u.op.toLoc).toFunctor.map δ.hom := by
    rw [comm, Iso.inv_hom_id_assoc]
  rw [NativeRuleRecords.vertical_square F u e.inv δ.hom state state' square]
  have cancel : (ι F T).map e.inv ≫ (ι F T).map e.hom = 𝟙 _ :=
    ((ι F T).mapIso e).inv_hom_id
  rw [reassoc_of% cancel]

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra R S] [Algebra R U] [Algebra k S] [Algebra k U]
  [IsScalarTower k R S] [IsScalarTower k R U]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (a : TotalCategory (polynomialTotalSemantics R)) (τ : diagramPolynomialTheory P v ≅ a.base)

/-- The relation-free vertex of Definition 8.5 allows the recovered state isomorphism to be paired
with its external theory isomorphism. -/
local instance wholeRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- Use the empty partial type of the vertex in Definition 8.5 to read the state equation underneath
the total coefficient comparison. -/
local instance wholePartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Use the polynomial vertex fiber over the source algebra to supply the state component of the
total identification in Construction 8.8. -/
local instance wholeSourceCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)
/-- Use the target model fiber of the same polynomial vertex to lift the commuting state equation to
a total arrow as in Setting 7.1. -/
local instance wholeTargetCategory : Category.{u+1,u+1} (NaturalModels U (P.theory v)) :=
  @NaturalModels.instCategory U inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

variable (f : BaseRing (R := R) P →ₐ[R] S)
  (x : RelativePoint P v (theoryFixedModel P v a τ).1 (theoryFixedModel P v a τ).2 f)

/-- The chart endpoint identification assembled with its original external
theory isomorphism and its entire recovered state isomorphism. -/
def theoryPointTotalIso :
    diagramTotalModel (semanticPointEquiv (R := R) P f) v ≅ extendedFixed (S := S) a :=
  (⟨τ, (theoryStatePointEquiv (S := S) P v a τ ⟨f, x⟩).2⟩ :
    TotalEndpointIso (polynomialTotalSemantics S) _ _).toIso

/-- This assembly is the actual whole endpoint isomorphism of the
all-theory chart equivalence on each literal component point. -/
theorem allTheoryPointEquiv_relative_iso :
    (allTheoryPointEquiv (S := S) P v a ⟨τ, f, x⟩).2 = theoryPointTotalIso P v a τ f x := rfl

/-- The whole native identification read from the coefficient-changed
chart point is the original identification's actual native functor image,
normalized at the source and by the same fixed original realization. -/
theorem theoryPointTotalIso_coefficient_state (b : S →ₐ[R] U) :
    theoryPointTotalIso P v a τ (b.comp f)
        (relativeCoefficientPoint P v (theoryFixedModel P v a τ).1
          (theoryFixedModel P v a τ).2 b f x) =
      (ι (polynomialTotalSemantics U) (diagramPolynomialTheory P v)).mapIso
          (theorySourceCoefficientIso P v f b).symm ≪≫
        (totalFunctor b.toRingHom).mapIso (theoryPointTotalIso P v a τ f x) ≪≫
        (ι (polynomialTotalSemantics U) a.base).mapIso (fixedTheoryCoefficientIso a.fiber b) := by
  let F := polynomialTotalSemantics U
  let e := theorySourceCoefficientIso P v f b
  let δ := fixedTheoryCoefficientIso a.fiber b
  let mapped := (totalFunctor b.toRingHom).map (theoryPointTotalIso P v a τ f x).hom
  let direct := (theoryPointTotalIso P v a τ (b.comp f)
    (relativeCoefficientPoint P v (theoryFixedModel P v a τ).1
      (theoryFixedModel P v a τ).2 b f x)).hom
  have comm : direct.fiber = e.inv ≫ mapped.fiber ≫ (F.map τ.hom.op.toLoc).toFunctor.map δ.hom := by
    exact congrArg Iso.hom (theoryStatePointEquiv_coefficient P v a τ f x b)
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  exact normalizedTotalHom F τ.hom e.symm δ mapped.fiber direct.fiber comm

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
