import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveQuotientDiagramCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionShapeRestriction
import Formal.SHIGURE.Part3.SemanticChanges.SetContextCoefficientFamily

/-! # Original diagram transport and all comparison two-cells

Theorem 8.12's naturality is generated from the already proved actual D1
transports. Original primitive objects are evaluated, transported by those
actual functors, and read back with the explicit inverse. The counit proves
naturality on every object, fixed identification and comparison.

Implementation notes: no completed pseudofunctor, equivalence or cocycle is
an input field. All source/target equivalences below are the constructed
original-data equivalences. Actual coefficient transport is CoGrothendieck.map;
actual context transport is the main native restriction, and the shape/fixed
and interchange cells are the existing D1 cells, transported as whole cells.
-/

universe j hj k hk j' hj' k' hk' j'' hj'' k'' hk''
universe b hb w hw b' hb' w' hw' b'' hb'' w'' hw'' a ha u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section Total
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  {B : Type b} [Category.{hb} B] {B' : Type b'} [Category.{hb'} B']
  (F : TheorySemantics.{b,hb,w,hw} B) (G : TheorySemantics.{b',hb',w',hw'} B')
  (ι : K ⥤ J) (d : K ⥤ TotalCategory F) (ι' : K' ⥤ J') (d' : K' ⥤ TotalCategory G)


/-- Original data is transported by an actual completion functor and the constructed whole-object reader. -/
def primitiveTotalTransport (H : DiagramCompletion ι d ⥤ DiagramCompletion ι' d') :
    PrimitiveTotalCompletion F ι d ⥤ PrimitiveTotalCompletion G ι' d' :=
  ((primitiveTotalDiagramEvaluationEquivalence F ι d).functor ⋙ H) ⋙ (primitiveTotalDiagramEvaluationEquivalence G ι' d').inverse

/-- Evaluation commutes with actual transport by the explicit original-object counit, on every comparison. -/
def primitiveTotalTransportEvaluationIso (H : DiagramCompletion ι d ⥤ DiagramCompletion ι' d') :
    primitiveTotalTransport F G ι d ι' d' H ⋙ (primitiveTotalDiagramEvaluationEquivalence G ι' d').functor ≅ (primitiveTotalDiagramEvaluationEquivalence F ι d).functor ⋙ H :=
  NatIso.ofComponents (fun D => (primitiveTotalDiagramEvaluationEquivalence G ι' d').counitIso.app (H.obj ((primitiveTotalDiagramEvaluationEquivalence F ι d).functor.obj D)))
    (fun f => (primitiveTotalDiagramEvaluationEquivalence G ι' d').counitIso.hom.naturality (H.map ((primitiveTotalDiagramEvaluationEquivalence F ι d).functor.map f)))

/-- Every actual two-cell, including χ, is read back on the complete original objects and maps. -/
def primitiveTotalTransportIso
    {H H' : DiagramCompletion ι d ⥤ DiagramCompletion ι' d'} (η : H ≅ H') :
    primitiveTotalTransport F G ι d ι' d' H ≅ primitiveTotalTransport F G ι d ι' d' H' :=
  CategoryTheory.Functor.isoWhiskerRight (CategoryTheory.Functor.isoWhiskerLeft (primitiveTotalDiagramEvaluationEquivalence F ι d).functor η) (primitiveTotalDiagramEvaluationEquivalence G ι' d').inverse

/-- The transported whole two-cell commutes with evaluation and the original recovering counits. -/
theorem primitiveTotalTransportIso_evaluation
    {H H' : DiagramCompletion ι d ⥤ DiagramCompletion ι' d'} (η : H ≅ H')
    (D : PrimitiveTotalCompletion F ι d) :
    (primitiveTotalDiagramEvaluationEquivalence G ι' d').functor.map ((primitiveTotalTransportIso F G ι d ι' d' η).hom.app D) ≫
        (primitiveTotalTransportEvaluationIso F G ι d ι' d' H').hom.app D =
      (primitiveTotalTransportEvaluationIso F G ι d ι' d' H).hom.app D ≫ η.hom.app ((primitiveTotalDiagramEvaluationEquivalence F ι d).functor.obj D) :=
  (primitiveTotalDiagramEvaluationEquivalence G ι' d').counitIso.hom.naturality (η.hom.app ((primitiveTotalDiagramEvaluationEquivalence F ι d).functor.obj D))

/-- Identity two-cells are transported as identity comparisons of the original data. -/
theorem primitiveTotalTransportIso_refl (H : DiagramCompletion ι d ⥤ DiagramCompletion ι' d') :
    primitiveTotalTransportIso F G ι d ι' d' (Iso.refl H) = Iso.refl (primitiveTotalTransport F G ι d ι' d' H) := by
  apply Iso.ext
  apply NatTrans.ext
  funext D
  exact (primitiveTotalDiagramEvaluationEquivalence G ι' d').inverse.map_id (H.obj ((primitiveTotalDiagramEvaluationEquivalence F ι d).functor.obj D))

/-- All composites of actual two-cells are preserved, so no interchange or cocycle is supplied as extra data. -/
theorem primitiveTotalTransportIso_trans
    {H H' H'' : DiagramCompletion ι d ⥤ DiagramCompletion ι' d'} (η : H ≅ H') (θ : H' ≅ H'') :
    primitiveTotalTransportIso F G ι d ι' d' (η ≪≫ θ) =
      primitiveTotalTransportIso F G ι d ι' d' η ≪≫ primitiveTotalTransportIso F G ι d ι' d' θ := by
  apply Iso.ext
  apply NatTrans.ext
  funext D
  exact (primitiveTotalDiagramEvaluationEquivalence G ι' d').inverse.map_comp (η.hom.app ((primitiveTotalDiagramEvaluationEquivalence F ι d).functor.obj D)) (θ.hom.app ((primitiveTotalDiagramEvaluationEquivalence F ι d).functor.obj D))

section Composition
variable {J'' : Type j''} [Category.{hj''} J''] {K'' : Type k''} [Category.{hk''} K'']
  {B'' : Type b''} [Category.{hb''} B'']
  (L : TheorySemantics.{b'',hb'',w'',hw''} B'') (ι'' : K'' ⥤ J'') (d'' : K'' ⥤ TotalCategory L)

/-- Two successive original-data transports compare with their actual composite by the same intermediate counit. -/
def primitiveTotalTransportComp
    (H : DiagramCompletion ι d ⥤ DiagramCompletion ι' d') (P : DiagramCompletion ι' d' ⥤ DiagramCompletion ι'' d'') :
    primitiveTotalTransport F G ι d ι' d' H ⋙ primitiveTotalTransport G L ι' d' ι'' d'' P ≅
      primitiveTotalTransport F L ι d ι'' d'' (H ⋙ P) :=
  (CategoryTheory.Functor.associator (primitiveTotalTransport F G ι d ι' d' H) ((primitiveTotalDiagramEvaluationEquivalence G ι' d').functor ⋙ P) (primitiveTotalDiagramEvaluationEquivalence L ι'' d'').inverse).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (CategoryTheory.Functor.associator (primitiveTotalTransport F G ι d ι' d' H) (primitiveTotalDiagramEvaluationEquivalence G ι' d').functor P).symm (primitiveTotalDiagramEvaluationEquivalence L ι'' d'').inverse ≪≫
    CategoryTheory.Functor.isoWhiskerRight (CategoryTheory.Functor.isoWhiskerRight (primitiveTotalTransportEvaluationIso F G ι d ι' d' H) P) (primitiveTotalDiagramEvaluationEquivalence L ι'' d'').inverse ≪≫
    CategoryTheory.Functor.isoWhiskerRight (CategoryTheory.Functor.associator (primitiveTotalDiagramEvaluationEquivalence F ι d).functor H P) (primitiveTotalDiagramEvaluationEquivalence L ι'' d'').inverse

end Composition
end Total

section D1Transports
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {B : Type b} [Category.{hb} B] {B' : Type b'} [Category.{hb'} B']
  (F : TheorySemantics.{b,hb,w,hw} B) (G : TheorySemantics.{b',hb',w',hw'} B')
  (ι : K ⥤ J) (d : K ⥤ TotalCategory F)

/-- Arbitrary actual meaning transport acts on every original total model and every original comparison. -/
def primitiveTotalPostcompose (H : TotalCategory F ⥤ TotalCategory G) :
    PrimitiveTotalCompletion F ι d ⥤ PrimitiveTotalCompletion G ι (d ⋙ H) :=
  primitiveTotalTransport F G ι d ι (d ⋙ H) (diagramCompletionPostcompose ι d H)

/-- The entire original transported edge is the actual image of its whole original theory/state edge. -/
theorem primitiveTotalPostcompose_edge (H : TotalCategory F ⥤ TotalCategory G)
    (D : PrimitiveTotalCompletion F ι d) {i l : J} (f : i ⟶ l) :
    ((primitiveTotalPostcompose F G ι d H).obj D).val.diagram.edge f = H.map (D.val.diagram.edge f) := rfl

/-- Moving fixed data retains its full original γ and state isomorphism, with the specified new identification. -/
def primitiveTotalChangeFixed {d' : K ⥤ TotalCategory F} (δ : d ≅ d') :
    PrimitiveTotalCompletion F ι d ⥤ PrimitiveTotalCompletion F ι d' :=
  primitiveTotalTransport F F ι d ι d' (diagramCompletionChangeFixed ι δ)

/-- Fixed-identification transport keeps the original component before composing the actual specified δ. -/
theorem primitiveTotalChangeFixed_component {d' : K ⥤ TotalCategory F} (δ : d ≅ d')
    (D : PrimitiveTotalCompletion F ι d) (q : K) :
    (((primitiveTotalChangeFixed F ι d δ).obj D).val.fixedIso q).toHom =
      (D.val.fixedIso q).toHom ≫ δ.hom.app q := by
  change (TotalEndpointIso.ofIso
    ((fixedIdentification ι d' ((diagramCompletionChangeFixed ι δ).obj
      (lawfulPrimitiveTotalCompletionEval F ι d D))).app q)).toHom = _
  rw [totalEndpointIso_ofIso_toHom]
  rfl

/-- D1's actual identity-transport two-cell is transported without an additional identity certificate. -/
def primitiveTotalPostcomposeIdCell :
    primitiveTotalTransport F F ι d ι d
      (diagramCompletionPostcompose ι d (𝟭 (TotalCategory F)) ⋙
        diagramCompletionChangeFixed ι (CategoryTheory.Functor.rightUnitor d)) ≅
      primitiveTotalTransport F F ι d ι d (𝟭 (DiagramCompletion ι d)) :=
  primitiveTotalTransportIso F F ι d ι d (diagramCompletionPostcomposeId ι d)

/-- Actual natural isomorphisms of meaning functors act on the original fixed γ/state data by D1's complete two-cell. -/
def primitiveTotalPostcomposeIsoCell {H H' : TotalCategory F ⥤ TotalCategory G} (η : H ≅ H') :
    primitiveTotalTransport F G ι d ι (d ⋙ H')
      (diagramCompletionPostcompose ι d H ⋙ diagramCompletionChangeFixed ι (CategoryTheory.Functor.isoWhiskerLeft d η)) ≅
      primitiveTotalPostcompose F G ι d H' :=
  primitiveTotalTransportIso F G ι d ι (d ⋙ H') (diagramCompletionPostcomposeIso ι d η)

variable {B'' : Type b''} [Category.{hb''} B'']

/-- D1's actual composition cell includes the fixed-diagram associator and all original comparison maps. -/
def primitiveTotalPostcomposeCompCell (L : TheorySemantics.{b'',hb'',w'',hw''} B'')
    (H : TotalCategory F ⥤ TotalCategory G) (P : TotalCategory G ⥤ TotalCategory L) :
    primitiveTotalTransport F L ι d ι (d ⋙ (H ⋙ P))
      ((diagramCompletionPostcompose ι d H ⋙ diagramCompletionPostcompose ι (d ⋙ H) P) ⋙
        diagramCompletionChangeFixed ι (CategoryTheory.Functor.associator d H P)) ≅
      primitiveTotalPostcompose F L ι d (H ⋙ P) :=
  primitiveTotalTransportIso F L ι d ι (d ⋙ (H ⋙ P)) (diagramCompletionPostcomposeComp ι d H P)

/-- D1's shape identity comparison retains the original fixed-diagram left unitor. -/
def primitiveTotalShapeRestrictionIdCell :
    primitiveTotalTransport F F ι d ι d
      (diagramCompletionShapeRestriction ι ι (𝟭 J) (𝟭 K)
        (CategoryTheory.Functor.leftUnitor ι ≪≫ (CategoryTheory.Functor.rightUnitor ι).symm) d ⋙
          diagramCompletionChangeFixed ι (CategoryTheory.Functor.leftUnitor d)) ≅
      primitiveTotalTransport F F ι d ι d (𝟭 (DiagramCompletion ι d)) :=
  primitiveTotalTransportIso F F ι d ι d (diagramCompletionShapeRestrictionId ι d)

variable {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (R : J' ⥤ J) (r : K' ⥤ K) (e : r ⋙ ι ≅ ι' ⋙ R)

/-- Restriction of the actual shape keeps all original vertices, edges and fixed identification components. -/
def primitiveTotalShapeRestriction :
    PrimitiveTotalCompletion F ι d ⥤ PrimitiveTotalCompletion F ι' (r ⋙ d) :=
  primitiveTotalTransport F F ι d ι' (r ⋙ d) (diagramCompletionShapeRestriction ι ι' R r e d)

/-- Every restricted edge is precisely the original edge at the actual shape map. -/
theorem primitiveTotalShapeRestriction_edge (D : PrimitiveTotalCompletion F ι d)
    {i l : J'} (f : i ⟶ l) :
    ((primitiveTotalShapeRestriction F ι d ι' R r e).obj D).val.diagram.edge f =
      D.val.diagram.edge (R.map f) := rfl

/-- Shape restriction transports the original fixed identification by exactly D1's specified shape square. -/
theorem primitiveTotalShapeRestriction_component (D : PrimitiveTotalCompletion F ι d) (q : K') :
    (((primitiveTotalShapeRestriction F ι d ι' R r e).obj D).val.fixedIso q).toHom =
      D.val.diagram.edge (e.inv.app q) ≫ (D.val.fixedIso (r.obj q)).toHom := by
  change (TotalEndpointIso.ofIso
    ((fixedIdentification ι' (r ⋙ d) ((diagramCompletionShapeRestriction ι ι' R r e d).obj
      (lawfulPrimitiveTotalCompletionEval F ι d D))).app q)).toHom = _
  rw [totalEndpointIso_ofIso_toHom]
  exact diagramCompletionShapeRestriction_fixed ι ι' R r e d (lawfulPrimitiveTotalCompletionEval F ι d D) q

variable {J'' : Type j''} [Category.{hj''} J''] {K'' : Type k''} [Category.{hk''} K'']

/-- D1's actual composite shape cell is transported whole, including its complete fixed identification. -/
def primitiveTotalShapeRestrictionCompCell (ι'' : K'' ⥤ J'')
    (S : J'' ⥤ J') (s : K'' ⥤ K') (f : s ⋙ ι' ≅ ι'' ⋙ S) :
    primitiveTotalTransport F F ι d ι'' (s ⋙ (r ⋙ d))
      (diagramCompletionShapeRestriction ι ι'' (S ⋙ R) (s ⋙ r)
        (diagramShapeSquareComp ι ι' ι'' R r e S s f) d ⋙
          diagramCompletionChangeFixed ι'' (CategoryTheory.Functor.associator s r d)) ≅
      primitiveTotalTransport F F ι d ι'' (s ⋙ (r ⋙ d))
        (diagramCompletionShapeRestriction ι ι' R r e d ⋙
          diagramCompletionShapeRestriction ι' ι'' S s f (r ⋙ d)) :=
  primitiveTotalTransportIso F F ι d ι'' (s ⋙ (r ⋙ d))
    (diagramCompletionShapeRestrictionComp ι ι' ι'' R r e S s f d)

/-- The actual coefficient/context versus shape interchange is D1's full native χ, read on original data. -/
def primitiveTotalShapePostcomposeCell (H : TotalCategory F ⥤ TotalCategory G) :
    primitiveTotalTransport F G ι d ι' (r ⋙ (d ⋙ H))
      ((diagramCompletionShapeRestriction ι ι' R r e d ⋙ diagramCompletionPostcompose ι' (r ⋙ d) H) ⋙
        diagramCompletionChangeFixed ι' (CategoryTheory.Functor.associator r d H)) ≅
    primitiveTotalTransport F G ι d ι' (r ⋙ (d ⋙ H))
      (diagramCompletionPostcompose ι d H ⋙ diagramCompletionShapeRestriction ι ι' R r e (d ⋙ H)) :=
  primitiveTotalTransportIso F G ι d ι' (r ⋙ (d ⋙ H)) (diagramCompletionShapePostcompose ι ι' R r e d H)

end D1Transports

section ActualFamilies
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  (family : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A B)
  {R S : A} (f : R ⟶ S) (ι : K ⥤ J) (d : K ⥤ TotalCategory (family.obj (.mk R)))

/-- Actual coefficient change uses the original coefficient strong transformation on the actual Grothendieck category. -/
def primitiveCoefficientDiagramTransport :
    PrimitiveTotalCompletion (family.obj (.mk R)) ι d ⥤
      PrimitiveTotalCompletion (family.obj (.mk S)) ι (d ⋙ Pseudofunctor.CoGrothendieck.map (family.map f.toLoc)) :=
  primitiveTotalPostcompose (family.obj (.mk R)) (family.obj (.mk S)) ι d
    (Pseudofunctor.CoGrothendieck.map (family.map f.toLoc))

/-- The entire coefficient-changed H is the actual Grothendieck image, including its original χ state component. -/
theorem primitiveCoefficientDiagramTransport_edge
    (D : PrimitiveTotalCompletion (family.obj (.mk R)) ι d) {i l : J} (g : i ⟶ l) :
    ((primitiveCoefficientDiagramTransport family f ι d).obj D).val.diagram.edge g =
      (Pseudofunctor.CoGrothendieck.map (family.map f.toLoc)).map (D.val.diagram.edge g) := rfl

end ActualFamilies

section ActualContexts
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {I : Type b} [Category.{hb} I] (C : SetTheory.ChosenInterpretations.{u} I)
  {U V : C.ClosedContextFamily} (inside : U ≤ V) (ι : K ⥤ J)
  (d : K ⥤ TotalCategory (C.models V).toPseudoFunctor')

/-- Actual context transport uses main's original supported model restriction on every native total object and H. -/
def primitiveContextDiagramTransport :
    PrimitiveTotalCompletion (C.models V).toPseudoFunctor' ι d ⥤
      PrimitiveTotalCompletion (C.models U).toPseudoFunctor' ι (d ⋙ C.contextModelRestriction inside) :=
  primitiveTotalPostcompose (C.models V).toPseudoFunctor' (C.models U).toPseudoFunctor' ι d
    (C.contextModelRestriction inside)

/-- The context-changed whole edge is the original native declaration restriction, with its actual theory/state interchange. -/
theorem primitiveContextDiagramTransport_edge
    (D : PrimitiveTotalCompletion (C.models V).toPseudoFunctor' ι d) {i l : J} (f : i ⟶ l) :
    ((primitiveContextDiagramTransport C inside ι d).obj D).val.diagram.edge f =
      (C.contextModelRestriction inside).map (D.val.diagram.edge f) := rfl

end ActualContexts

section OriginalQuotients
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (d : K ⥤ TotalModel.{u})

/-- Original quotient packets are transported by actual native set-model functors and the complete original quotient reader. -/
def primitiveQuotientPostcompose (H : TotalModel.{u} ⥤ TotalModel.{u}) :
    PrimitiveQuotientCompletion ι d ⥤ PrimitiveQuotientCompletion ι (d ⋙ H) :=
  ((primitiveQuotientDiagramEvaluationEquivalence ι d).functor ⋙ diagramCompletionPostcompose ι d H) ⋙
    (primitiveQuotientDiagramEvaluationEquivalence ι (d ⋙ H)).inverse

/-- Every transported original quotient is exactly the inverse whole-Hom reading of the actual image H. -/
theorem primitiveQuotientPostcompose_edge (H : TotalModel.{u} ⥤ TotalModel.{u})
    (D : PrimitiveQuotientCompletion ι d) {i l : J} (f : i ⟶ l) :
    ((primitiveQuotientPostcompose ι d H).obj D).val.diagram.edge f =
      PrimitiveChangeQuotient.ofTotalHom (H.map (D.val.diagram.actualEdge f)) := rfl

variable {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (R : J' ⥤ J) (r : K' ⥤ K) (e : r ⋙ ι ≅ ι' ⋙ R)

/-- Shape restriction on the whole original quotient packet, with its actual fixed-identification comparison. -/
def primitiveQuotientShapeRestriction :
    PrimitiveQuotientCompletion ι d ⥤ PrimitiveQuotientCompletion ι' (r ⋙ d) :=
  ((primitiveQuotientDiagramEvaluationEquivalence ι d).functor ⋙
    diagramCompletionShapeRestriction ι ι' R r e d) ⋙
      (primitiveQuotientDiagramEvaluationEquivalence ι' (r ⋙ d)).inverse

/-- Restriction preserves the literal original primitive quotient, not just its actual image. -/
theorem primitiveQuotientShapeRestriction_edge (D : PrimitiveQuotientCompletion ι d)
    {i l : J'} (f : i ⟶ l) :
    ((primitiveQuotientShapeRestriction ι d ι' R r e).obj D).val.diagram.edge f =
      D.val.diagram.edge (R.map f) :=
  PrimitiveChangeQuotient.ofTotalHom_toTotalHom (D.val.diagram.edge (R.map f))

end OriginalQuotients
end SHIGURE.ConstrainedChanges
