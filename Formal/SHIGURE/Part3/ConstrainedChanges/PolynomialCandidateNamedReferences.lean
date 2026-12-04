import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReferenceParameters
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReferenceChartRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReferenceNativeComponents
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseFrames

/-! # Fixed identifications on the entire original named signature -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE SemanticChanges MvPolynomial CategoryTheory

variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]

/-- The values at a fixed vertex determine its structure independently of a
candidate. The ambient labels outside the vertex are unused by its named language. -/
private def referenceData (v : V.FixedVertex) (values : V.ReferenceValues k)
    (parameters : V.ReferenceParameters k) (c : k →+* R) : SemanticData V.signature R := by
  classical
  exact {
    primitive := fun f => NaturalPolynomialMap.evaluate fun j =>
      if h : (V.primitiveOwner f).At v.val then MvPolynomial.map c (values ⟨v, ⟨f, h⟩⟩ j) else 0
    edge := fun _ => NaturalLinearMap.ofMatrix 0
    frame := fun _ => NaturalLinearMap.ofMatrix 1
    frameInverse := fun _ => NaturalLinearMap.ofMatrix 1
    parameter := fun i => if h : V.parameterAt v.val i then c (parameters ⟨v, ⟨i, h⟩⟩) else 0 }

variable (C : V.ChartDeclarations) (N : V.NativeSource k)
variable (values : V.ReferenceValues k) (parameters : V.ReferenceParameters k)
variable (c : k →+* R)

/-- Interpret the same original signature on its fixed reference values. -/
def namedReferenceStructure (v : V.FixedVertex) : SHIGURE.Structure (namedSignature C N v.val) :=
  namedStructure (T := T) C N c (referenceData v values parameters c)

/-- Independent preservation conditions for the entire fixed reference structure. -/
structure NamedReferencesHold (A : SemanticData V.signature R) : Prop where
  primitive : ∀ i, (V.referencePrimitive values i).Holds c A
  parameter : referenceParametersHold parameters c A
  chart : referenceChartsHold C A
  nativeComponent : referenceNativeComponentsHold N values c A

/-- Apply the candidate's forward frame, with identity on the coefficient sort. -/
def referenceFrameCarrier (A : SemanticData V.signature R) (v : V.FixedVertex) :
    (s : V.PartISort v.val) → V.partICarrier v.val T s → V.partICarrier v.val T s
  | none => id
  | some s => ((V.frame v s.down).natural A).run

private theorem referencePrimitiveValue (v : V.FixedVertex) (p : V.PrimitiveAt v.val)
    (j : Fin (V.rank (V.output p.val))) (x : V.signature.InputCoordinate p.val → T) :
    ((referenceData v values parameters c).primitive p.val j).run x =
      aeval x (MvPolynomial.map c (values ⟨v,p⟩ j)) := by
  classical
  simp only [referenceData, dif_pos p.property, NaturalPolynomialMap.evaluate, NaturalScalarOperation.evaluate]

private theorem referencePrimitive_comm {A : SemanticData V.signature R}
    (h : NamedReferencesHold C N values parameters c A) (v : V.FixedVertex) (p : V.PrimitiveAt v.val)
    (x : Assignment (V.partICarrier v.val T) (V.partIPrimitiveArity v.val p).inputs) :
    referenceFrameCarrier A v (V.partIPrimitiveArity v.val p).output (partIPrimitiveValue A p x) =
      partIPrimitiveValue (referenceData v values parameters c) p (x.map (referenceFrameCarrier A v)) := by
  funext j
  have e := congrFun (h.primitive ⟨v,p⟩ T
    (fun z => x (finVar (V.partIPrimitiveInput v.val p) z.1) z.2)) j
  exact e.trans (referencePrimitiveValue values parameters c v p j _).symm

private theorem referenceNativeComponent_comm {A : SemanticData V.signature R}
    (h : NamedReferencesHold C N values parameters c A) (v : V.FixedVertex) (q : V.NativeComponentAt N v.val)
    (x : Assignment (V.partICarrier v.val T) q.arity.inputs) :
    nativeComponentValue A q x =
      nativeComponentValue (referenceData v values parameters c) q (x.map (referenceFrameCarrier A v)) := by
  have e := h.nativeComponent ⟨v,q⟩ T
    (fun z => x (finVar (V.partIPrimitiveInput v.val q.primitive) z.1) z.2)
  exact e.trans (referencePrimitiveValue values parameters c v q.primitive q.index _).symm

private theorem referenceBuiltin_comm {A : SemanticData V.signature R}
    (h : NamedReferencesHold C N values parameters c A) (v : V.FixedVertex)
    (b : V.PartIBuiltin v.val k)
    (declared : C.includesOperation (k := k) (v := v.val) (Operation.total (.inl b)))
    (x : Assignment (V.partICarrier v.val T) (V.partIBuiltinArity v.val b).inputs) :
    referenceFrameCarrier A v (V.partIBuiltinArity v.val b).output (partIBuiltinValue c A b x) =
      partIBuiltinValue c (referenceData v values parameters c) b (x.map (referenceFrameCarrier A v)) := by
  cases b with
  | vectorZero s => exact map_zero ((V.frame v s).natural A).run
  | vectorAdd s => exact map_add ((V.frame v s).natural A).run _ _
  | vectorSmul s => exact map_smul ((V.frame v s).natural A).run _ _
  | scalarConstant a => rfl
  | scalarParameter i hi =>
    classical
    change algebraMap R T (A.parameter i) =
      algebraMap R T ((referenceData v values parameters c).parameter i)
    simpa only [referenceData, dif_pos hi] using congrArg (algebraMap R T) (h.parameter ⟨v, ⟨i, hi⟩⟩)
  | scalarAdd => rfl
  | scalarMul => rfl
  | coordinate s hs j =>
    exact (h.chart.1 ⟨v, ⟨s, hs⟩, ⟨j, declared⟩⟩ T (x .here)).symm
  | vectorOfCoordinates s hs =>
    let coords (j : Fin (V.rank s.val)) : T :=
      x (finVar (fun _ : Fin (V.rank s.val) => (none : V.PartISort v.val)) j)
    exact funext (fun j => h.chart.2 ⟨v, ⟨⟨s, hs⟩, declared⟩⟩ j T coords)

/-- The candidate frame is a full map into the fixed reference structure.
There is one branch for each family of original names, including native
scalar components and authored coordinate operations. -/
def namedReferenceMap {A : SemanticData V.signature R}
    (h : NamedReferencesHold C N values parameters c A) (v : V.FixedVertex) :
    SHIGURE.StructureMap (namedStructure (T := T) (v := v.val) C N c A)
      (namedReferenceStructure (T := T) C N values parameters c v) where
  onSort := referenceFrameCarrier A v
  total_comm
    | ⟨.inl b, hb⟩, x => referenceBuiltin_comm C N values parameters c h v b hb x
    | ⟨.inr p, _⟩, x => referencePrimitive_comm C N values parameters c h v p.val x
  relation_mem r := r.elim
  partial_mem p := p.elim
  partial_comm p := p.elim
  quantity_comm
    | .inl p, x => referencePrimitive_comm C N values parameters c h v p.down.val x
    | .inr q, x => referenceNativeComponent_comm C N values parameters c h v q x

/-- The candidate's actual frame and inverse give a genuine named reference
isomorphism with the coefficient map fixed to identity. -/
def namedReferenceIso (A : SemanticObject (rawPresentation V.signature k) c)
    (h : NamedReferencesHold C N values parameters c A.val) (v : V.FixedVertex) :
    namedStructure (T := T) (v := v.val) C N c A.val ≅ namedReferenceStructure (T := T) C N values parameters c v :=
  (namedReferenceMap C N values parameters c h v).iso_of_bijective_reflects
    (by
      intro s
      cases s with
      | none => exact Function.bijective_id
      | some a =>
        let f := V.frame v a.down
        change Function.Bijective ((f.natural A.val).run (S := T))
        exact ⟨Function.LeftInverse.injective (fun x => (f.inverse_pair c A T x).2),
          Function.RightInverse.surjective (fun x => (f.inverse_pair c A T x).1)⟩)
    (fun r => r.elim) (fun p => p.elim)

/-- The map of the reference isomorphism is exactly the candidate frame. -/
theorem namedReferenceIso_hom_apply (A : SemanticObject (rawPresentation V.signature k) c)
    (h : NamedReferencesHold C N values parameters c A.val) (v : V.FixedVertex)
    (s : V.PartISort v.val) (x : V.partICarrier v.val T s) :
    (namedReferenceIso C N values parameters c A h v).hom.onSort s x = referenceFrameCarrier A.val v s x :=
  rfl

/-- Recover every original reference square from full named structure maps
with the candidate's forward frames and identity on the coefficient sort. -/
theorem NamedReferencesHold.of_maps {A : SemanticData V.signature R}
    (maps : ∀ (v : V.FixedVertex) (T : Type u) [CommRing T] [Algebra R T],
      ∃ f : StructureMap (namedStructure (T := T) (v := v.val) C N c A)
          (namedReferenceStructure (T := T) C N values parameters c v),
        f.onSort = referenceFrameCarrier (T := T) A v) :
    NamedReferencesHold C N values parameters c A := by
  constructor
  · intro i T _ _ x
    obtain ⟨f, hf⟩ := maps i.1 T
    let p := i.2
    let args := finAssignment (X := V.partICarrier i.1.val T) (V.partIPrimitiveInput i.1.val p) (fun a j => x ⟨a, j⟩)
    have relation :
        referenceFrameCarrier A i.1 (V.partIPrimitiveOutput i.1.val p) (partIPrimitiveValue A p args) =
          partIPrimitiveValue (referenceData i.1 values parameters c) p
            (args.map (referenceFrameCarrier A i.1)) := by
      cases tag : V.kind p.val with
      | false =>
        let op : (namedSignature C N i.1.val).Total := ⟨.inr ⟨p, tag⟩, trivial⟩
        have e := f.total_comm op args
        rw [hf] at e
        exact e
      | true =>
        let op : (namedSignature C N i.1.val).Quantity := .inl ⟨⟨p, tag⟩⟩
        have e := f.quantity_comm op args
        rw [hf] at e
        exact e
    have source : (fun z : V.signature.InputCoordinate p.val =>
        args (finVar (V.partIPrimitiveInput i.1.val p) z.1) z.2) = x := by
      funext z
      rw [show args (finVar (V.partIPrimitiveInput i.1.val p) z.1) =
        (fun j => x ⟨z.1, j⟩) from finAssignment_finVar _ _ _]
    have target : (fun z : V.signature.InputCoordinate p.val =>
        (args.map (referenceFrameCarrier A i.1)) (finVar (V.partIPrimitiveInput i.1.val p) z.1) z.2) =
        (fun z => (((V.referencePrimitive values i).input z.1).natural A).run
          (fun j => x ⟨z.1,j⟩) z.2) := by
      funext z
      change (((V.referencePrimitive values i).input z.1).natural A).run
        (args (finVar (V.partIPrimitiveInput i.1.val p) z.1)) z.2 = _
      rw [show args (finVar (V.partIPrimitiveInput i.1.val p) z.1) =
        (fun j => x ⟨z.1, j⟩) from finAssignment_finVar _ _ _]
    funext j
    have e := congrFun relation j
    change (((V.referencePrimitive values i).output).natural A).run
      (fun l => (A.primitive p.val l).run
        (fun z => args (finVar (V.partIPrimitiveInput i.1.val p) z.1) z.2)) j =
      ((referenceData i.1 values parameters c).primitive p.val j).run
        (fun z => (args.map (referenceFrameCarrier A i.1)) (finVar (V.partIPrimitiveInput i.1.val p) z.1) z.2) at e
    rw [source, target, referencePrimitiveValue] at e
    exact e
  · intro i
    obtain ⟨f, hf⟩ := maps i.1 R
    let op : (namedSignature C N i.1.val).Total := ⟨.inl (.scalarParameter i.2.val i.2.property), trivial⟩
    have e := f.total_comm op Assignment.empty
    rw [hf] at e
    change algebraMap R R (A.parameter i.2.val) =
      algebraMap R R ((referenceData i.1 values parameters c).parameter i.2.val) at e
    classical
    simpa only [referenceData, dif_pos i.2.property, Algebra.algebraMap_self_apply] using e
  · constructor
    · intro i T _ _ x
      obtain ⟨f, hf⟩ := maps i.1 T
      let op : (namedSignature C N i.1.val).Total :=
        ⟨.inl (.coordinate i.2.1.val i.2.1.property i.2.2.val), i.2.2.property⟩
      have e := f.total_comm op (.cons x .empty)
      rw [hf] at e
      exact e.symm
    · intro i j T _ _ x
      obtain ⟨f, hf⟩ := maps i.1 T
      let s := i.2.val
      let op : (namedSignature C N i.1.val).Total :=
        ⟨.inl (.vectorOfCoordinates s.val s.property), i.2.property⟩
      let Γ : Fin (V.rank s.val.val) → V.PartISort i.1.val := fun _ => none
      let args := finAssignment (X := V.partICarrier i.1.val T) Γ x
      have e := f.total_comm op args
      rw [hf] at e
      have coords : (fun l => args (finVar Γ l)) = x := by
        funext l
        exact finAssignment_finVar (X := V.partICarrier i.1.val T) Γ x l
      have eq : ((V.frame i.1 s.val).natural A).run (S := T) (fun l => args (finVar Γ l)) =
          fun l => args (finVar Γ l) := e
      let framed (y : Fin (V.rank s.val.val) → T) := ((V.frame i.1 s.val).natural A).run (S := T) y j
      exact (congrArg framed coords.symm).trans ((congrFun eq j).trans (congrFun coords j))
  · intro i T _ _ x
    obtain ⟨f, hf⟩ := maps i.1 T
    let p := i.2.primitive
    let args := finAssignment (X := V.partICarrier i.1.val T) (V.partIPrimitiveInput i.1.val p) (fun a j => x ⟨a, j⟩)
    have e := f.quantity_comm (.inr i.2) args
    rw [hf] at e
    have eq : nativeComponentValue A i.2 args =
        nativeComponentValue (referenceData i.1 values parameters c) i.2
          (args.map (referenceFrameCarrier A i.1)) := e
    have source : (fun z : V.signature.InputCoordinate p.val =>
        args (finVar (V.partIPrimitiveInput i.1.val p) z.1) z.2) = x := by
      funext z
      rw [show args (finVar (V.partIPrimitiveInput i.1.val p) z.1) =
        (fun j => x ⟨z.1, j⟩) from finAssignment_finVar _ _ _]
    have target : (fun z : V.signature.InputCoordinate p.val =>
        (args.map (referenceFrameCarrier A i.1)) (finVar (V.partIPrimitiveInput i.1.val p) z.1) z.2) =
        (fun z => (((V.referencePrimitive values ⟨i.1,p⟩).input z.1).natural A).run
          (fun j => x ⟨z.1,j⟩) z.2) := by
      funext z
      change (((V.referencePrimitive values ⟨i.1,p⟩).input z.1).natural A).run
        (args (finVar (V.partIPrimitiveInput i.1.val p) z.1)) z.2 = _
      rw [show args (finVar (V.partIPrimitiveInput i.1.val p) z.1) =
        (fun j => x ⟨z.1, j⟩) from finAssignment_finVar _ _ _]
    unfold nativeComponentValue at eq
    rw [source, target, referencePrimitiveValue] at eq
    exact eq

/-- The original reference equations are exactly the existence of full
named isomorphisms using the candidate frames at every test algebra. -/
theorem namedReferences_iff_isomorphisms (A : SemanticObject (rawPresentation V.signature k) c) :
    NamedReferencesHold C N values parameters c A.val ↔
      ∀ (v : V.FixedVertex) (T : Type u) [CommRing T] [Algebra R T],
        ∃ e : namedStructure (T := T) (v := v.val) C N c A.val ≅
            namedReferenceStructure (T := T) C N values parameters c v,
          e.hom.onSort = referenceFrameCarrier (T := T) A.val v := by
  constructor
  · intro h v T _ _
    exact ⟨namedReferenceIso (T := T) C N values parameters c A h v, rfl⟩
  · intro h
    apply NamedReferencesHold.of_maps
    intro v T _ _
    obtain ⟨e, he⟩ := h v T
    exact ⟨e.hom, he⟩

/-- A full original comparison commutes with the complete named reference
isomorphism, including its coefficient component. -/
theorem namedReferenceIso_comparison
    (A B : SemanticObject (rawPresentation V.signature k) c)
    (hA : NamedReferencesHold C N values parameters c A.val)
    (hB : NamedReferencesHold C N values parameters c B.val)
    (g : SemanticComparison A.val B.val) (v : V.FixedVertex) :
    (namedComparisonMap (v := v.val) (T := T) C N c g) ≫
        (namedReferenceIso (T := T) C N values parameters c B hB v).hom =
      (namedReferenceIso (T := T) C N values parameters c A hA v).hom := by
  apply StructureMap.ext
  intro s x
  cases s with
  | none => rfl
  | some s => exact (V.frame v s.down).natural_comm g x

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
