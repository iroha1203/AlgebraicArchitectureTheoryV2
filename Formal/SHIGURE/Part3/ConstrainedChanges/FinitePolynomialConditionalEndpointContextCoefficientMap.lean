import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointCoefficient

/-! # Coefficient change of all marked original fixed endpoints -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients PolynomialTotalTerminals

/-- Projecting the endpoint transport to the underlying total category
retains its two comparisons and the image of the original identification. -/
private theorem endpointFiberMap_core_iso {C C' M M' : Type*}
    [Groupoid C] [Groupoid C'] [Category M] [Category M']
    {F : C ⥤ Core M} {F' : C' ⥤ Core M'} (L : C ⥤ C') (B : M ⥤ M')
    (e : L ⋙ F' ≅ F ⋙ B.core) (a : Core M) (a' : Core M') (δ : B.core.obj a ≅ a')
    (x : EndpointFiber F a) :
    ((endpointFiberMap L B.core e a a' δ).obj x).iso.hom.iso =
      (e.app x.fst).hom.iso ≪≫ B.mapIso x.iso.hom.iso ≪≫ δ.hom.iso := by
  apply Iso.ext
  rfl

/-- Inverting a core comparison reads the inverse of its original
underlying isomorphism. -/
private theorem endpoint_core_inv_iso {M : Type*} [Category M] {X Y : Core M} (δ : X ≅ Y) :
    δ.inv.iso = δ.hom.iso.symm := by
  have named : δ = Core.isoMk δ.hom.iso := Iso.ext rfl
  exact (congrArg (fun e : X ≅ Y => e.inv.iso) named).trans rfl

/-- Literal endpoint presentations insert only identity transports. Do
the categorical normalization before specializing to the total categories. -/
private theorem coefficientEndpointIso_refl {M M' : Type*} [Category M] [Category M']
    (B : M ⥤ M') {X Y : M} {X' Y' : M'} (α : X ≅ Y)
    (s : X' ≅ B.obj X) (t : Y' ≅ B.obj Y) :
    (Iso.refl X').symm ≪≫ (s ≪≫ B.mapIso α ≪≫ t.symm) ≪≫ Iso.refl Y' =
      Iso.isoCongr s.symm t.symm (B.mapIso ((Iso.refl X).symm ≪≫ α ≪≫ Iso.refl Y)) := by
  simp only [Iso.refl_symm, Iso.refl_trans, Iso.trans_refl, Iso.isoCongr_apply, Iso.symm_symm_eq]

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (b : R →ₐ[k] S) (E : IndexedSemanticDiagram P (R := R))

local notation "sourceEndpoint" => FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
local notation "targetEndpoint" => FinitePolynomialConditional.endpoint (R := S) P Q same T edge side
local notation "newFixed" => object P b E
local notation "coefEndpoint" => endpointCoefficientIso P Q same T edge side b
local notation "oldFiber" => EndpointFiber sourceEndpoint (Functor.obj sourceEndpoint E)
local notation "newFiber" => EndpointFiber targetEndpoint (Functor.obj targetEndpoint newFixed)

/-- Coefficient change of the actual fixed diagram and its selected
endpoint, using the owning native endpoint coefficient comparison. -/
def fixedDiagramEndpointCoefficient :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    oldFiber ⥤ newFiber := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact endpointFiberMap (indexedSemanticCoefficientFunctor P Q same T b)
    (totalFunctor b.toRingHom).core coefEndpoint ((sourceEndpoint).obj E)
    ((targetEndpoint).obj newFixed) ((coefEndpoint).app E).symm

local notation "coefficientMap" => fixedDiagramEndpointCoefficient P Q same T edge side b E

/-- The actual coefficient map has the same source and fixed-target
comparisons on the whole core endpoint object. -/
theorem fixedDiagramEndpointCoefficient_total :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ∀ x : oldFiber,
      ((coefficientMap).obj x).iso.hom.iso =
        ((coefEndpoint).app x.fst).hom.iso ≪≫
          (totalFunctor b.toRingHom).mapIso x.iso.hom.iso ≪≫
          ((coefEndpoint).app E).hom.iso.symm := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro x
  dsimp only [fixedDiagramEndpointCoefficient]
  rw [endpointFiberMap_core_iso, Iso.symm_hom, endpoint_core_inv_iso]

/-- At the source, the original endpoint coefficient comparison is the
native coefficient equality at that literal diagram vertex. -/
private theorem endpointCoefficientIso_source_core (D : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ((endpointCoefficientIso P Q same T edge .source b).app D).hom.iso =
      eqToIso (vertexEquality P Q same b D edge.1) := rfl

/-- At the target, the original endpoint coefficient comparison is the
native coefficient equality at that literal diagram vertex. -/
private theorem endpointCoefficientIso_target_core (D : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ((endpointCoefficientIso P Q same T edge .target b).app D).hom.iso =
      eqToIso (vertexEquality P Q same b D edge.2.1) := rfl

/-- The actual coefficient map on the endpoint fiber reads the same original
whole external identification at the two coefficient-extended vertices. -/
theorem fixedDiagramEndpointCoefficient_alpha :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    ∀ x : oldFiber,
      fixedEndpointAlphaAtShape P Q same T edge side newFixed ((coefficientMap).obj x) =
        externalEndpointCoefficientIso P Q same b (selectedVertex Q edge side)
          (fixedEndpointAlphaAtShape P Q same T edge side E x) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  intro x
  cases side with
  | source =>
      simp only [fixedEndpointAlphaAtShape, endpointAtShapeIso, fixedDiagramEndpointCoefficient_total,
        endpointCoefficientIso_source_core, externalEndpointCoefficientIso]
      exact coefficientEndpointIso_refl (totalFunctor b.toRingHom) x.iso.hom.iso
        (eqToIso (vertexEquality P Q same b x.fst edge.1))
        (eqToIso (vertexEquality P Q same b E edge.1))
  | target =>
      simp only [fixedEndpointAlphaAtShape, endpointAtShapeIso, fixedDiagramEndpointCoefficient_total,
        endpointCoefficientIso_target_core, externalEndpointCoefficientIso]
      exact coefficientEndpointIso_refl (totalFunctor b.toRingHom) x.iso.hom.iso
        (eqToIso (vertexEquality P Q same b x.fst edge.2.1))
        (eqToIso (vertexEquality P Q same b E edge.2.1))

/-- Coefficient change keeps the original representative mark and every
original fixed-endpoint arrow, with the fixed diagram extended by the same
native coefficient functor. -/
def markedEndpointCoefficient :
    MarkedIndexedEndpoint P Q same T edge side E ⥤
      MarkedIndexedEndpoint P Q same T edge side newFixed := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact {
    obj := fun x => ⟨(coefficientMap).obj x.1, ⟨x.2.val, by
      rw [fixedDiagramEndpointCoefficient_alpha, externalEndpointCoefficientIso_base]
      exact x.2.property⟩⟩
    map := fun f => InducedCategory.homMk ((coefficientMap).map f.hom)
    map_id := fun x => by
      apply InducedCategory.hom_ext
      exact (coefficientMap).map_id x.1
    map_comp := fun f g => by
      apply InducedCategory.hom_ext
      exact (coefficientMap).map_comp f.hom g.hom }

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
