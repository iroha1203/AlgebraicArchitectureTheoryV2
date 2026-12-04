import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceComparisonSquares

/-! # Recover all comparisons from the full original named model diagram -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable {S : NamedSource V k} (I : S.Interpreted)
variable (c : k →+* R)

/-- A comparison can be read from the original Part I diagram. The linear
family is indexed by the original declaration labels. Every sort and
primitive has an occurrence, and the vertex isomorphisms supply the
primitive squares there. -/
structure ModelComparison (A B : SemanticObject I.generator.presentation c) where
  onCarrier {T : Type u} [CommRing T] [Algebra R T] (s : Fin V.carrierCount) :
    (Fin (V.rank s) → T) ≃ₗ[T] (Fin (V.rank s) → T)
  natural {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (s : Fin V.carrierCount) (x : Fin (V.rank s) → S) :
    (fun i => f (onCarrier s x i)) = onCarrier s (fun i => f (x i))
  vertex (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :
    I.modelAt c A v T ≅ I.modelAt c B v T
  coefficient (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] (x : T) :
    (vertex v T).hom.hom.onSort none x = x
  vector (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T]
      (s : V.SortAt v) (x : Fin (V.rank s.val) → T) :
    (vertex v T).hom.hom.onSort (V.vectorSort v s) x = onCarrier s.val x
  word (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    I.WordSquare c T p (vertex a T).hom (vertex b T).hom
  frame {T : Type u} [CommRing T] [Algebra R T] (f : Fin V.signature.fixedCount)
      (x : Fin (V.rank (V.signature.fixedCarrier f)) → T) :
    (B.val.frame f).run (onCarrier (V.signature.fixedCarrier f) x) = (A.val.frame f).run x
  fixedSort {T : Type u} [CommRing T] [Algebra R T] (s : Fin V.carrierCount) :
    V.signature.fixedSort s → onCarrier (T := T) s = LinearEquiv.refl T _
  parameter : A.val.parameter = B.val.parameter

namespace ModelComparison

variable {I c} {A B : SemanticObject I.generator.presentation c}

/-- All comparison data are determined by the linear maps on the global labels. -/
theorem ext_carrier {f g : I.ModelComparison c A B}
    (same : @f.onCarrier = @g.onCarrier) : f = g := by
  have vertices : @f.vertex = @g.vertex := by
    funext v T _ _
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply StructureMap.ext
    intro s x
    cases s with
    | none => exact (f.coefficient v T x).trans (g.coefficient v T x).symm
    | some s =>
      exact (f.vector v T s.down x).trans (by rw [same]; exact (g.vector v T s.down x).symm)
  cases f
  cases g
  cases same
  cases vertices
  rfl

/-- Interpret each comparison as a genuine family of named Part I isomorphisms
with structural commutation along every written word. -/
def ofSemantic (m : SemanticComparison A.val B.val) : I.ModelComparison c A B where
  onCarrier := m.onCarrier
  natural := m.natural
  vertex := I.vertexModelIso c m
  coefficient := by intros; rfl
  vector := by intros; rfl
  word := by
    intro T _ _ a b p
    exact I.vertexModelIso_square c m T p
  frame := m.frame
  fixedSort := m.fixedSort
  parameter := m.parameter

private theorem primitive_at (m : I.ModelComparison c A B)
    {T : Type u} [CommRing T] [Algebra R T] (v : Fin V.vertexCount) (p : V.PrimitiveAt v)
    (x : V.signature.InputCoordinate p.val → T) :
    m.onCarrier (V.output p.val) (fun j => (A.val.primitive p.val j).run x) =
      fun j => (B.val.primitive p.val j).run
        (fun i => m.onCarrier (V.input p.val i.1) (fun z => x ⟨i.1, z⟩) i.2) := by
  let Γ := V.partIPrimitiveInput v p
  let e : Assignment (V.partICarrier v T) (finContext Γ) :=
    finAssignment Γ (fun i j => x ⟨i, j⟩)
  let f := (m.vertex v T).hom.hom
  have preservation :
      f.onSort (V.partIPrimitiveOutput v p) (partIPrimitiveValue.{u, u, u} (v := v) (T := T) A.val p e) =
        partIPrimitiveValue.{u, u, u} (v := v) (T := T) B.val p (e.map f.onSort) := by
    cases h : V.kind p.val with
    | false => exact f.total_comm ⟨.inr ⟨p, h⟩, trivial⟩ e
    | true => exact f.quantity_comm (.inl ⟨⟨p, h⟩⟩) e
  let output : V.SortAt v := ⟨V.output p.val, V.outputAt v p.val p.property⟩
  change (m.vertex v T).hom.hom.onSort (V.vectorSort v output)
      (partIPrimitiveValue.{u, u, u} (v := v) (T := T) A.val p e) =
    partIPrimitiveValue.{u, u, u} (v := v) (T := T) B.val p (e.map f.onSort) at preservation
  rw [m.vector v T output] at preservation
  change m.onCarrier (V.output p.val)
      (fun j => (A.val.primitive p.val j).run (fun i => e (finVar Γ i.1) i.2)) =
    fun j => (B.val.primitive p.val j).run
      (fun i => f.onSort (Γ i.1) (e (finVar Γ i.1)) i.2) at preservation
  simp only [e, finAssignment_finVar] at preservation
  have inputs (i : V.signature.InputCoordinate p.val) :
      f.onSort (Γ i.1) (fun j => x ⟨i.1, j⟩) i.2 =
        m.onCarrier (V.input p.val i.1) (fun j => x ⟨i.1, j⟩) i.2 :=
    congrFun (m.vector v T ⟨V.input p.val i.1, V.inputAt v p.val p.property i.1⟩ _) i.2
  simpa only [inputs] using preservation

private theorem generator_component (m : I.ModelComparison c A B)
    {T : Type u} [CommRing T] [Algebra R T] (g : Fin V.generatorCount)
    (s : V.SortAt (V.source g)) (x : Fin (V.rank s.val) → T) :
    m.onCarrier (V.onSort g s).val (((V.component g s).natural A.val).run x) =
      ((V.component g s).natural B.val).run (m.onCarrier s.val x) := by
  let p : V.Word (V.source g) (V.target g) := .snoc g .nil
  have h := congrArg
    (fun f : I.modelAt c A (V.source g) T ⟶
        (I.wordInterpretation p).pullbackModel (I.modelAt c B (V.target g) T) =>
      f.hom.onSort (V.vectorSort _ s) x) (m.word T p)
  simp only [Model.comp_apply, Interpretation.pullback_map_apply] at h
  change (m.vertex (V.target g) T).hom.hom.onSort (V.vectorSort _ (V.onSort g s))
      ((I.wordStructureMap c A p (T := T)).onSort (V.vectorSort _ s) x) =
    (I.wordStructureMap c B p (T := T)).onSort (V.vectorSort _ s)
      ((m.vertex (V.source g) T).hom.hom.onSort (V.vectorSort _ s) x) at h
  simp only [I.wordStructureMap_onSort c A p, I.wordStructureMap_onSort c B p, m.vector] at h
  exact h

private theorem raw_edge (m : I.ModelComparison c A B)
    {T : Type u} [CommRing T] [Algebra R T] (e : Fin V.signature.edgeCount)
    (x : Fin (V.rank (V.signature.source e)) → T) :
    m.onCarrier (V.signature.target e) ((A.val.edge e).run x) =
      (B.val.edge e).run (m.onCarrier (V.signature.source e) x) := by
  let numbering : V.StateIndex ≃ Fin V.signature.edgeCount := Finite.equivFin _
  let i := numbering.symm e
  have he : (V.component i.1 i.2).edge = e := numbering.apply_symm_apply e
  suffices ∀ {s t} (E : ComponentAt V.signature s t),
      (∀ y : Fin (V.rank s) → T,
        m.onCarrier t ((E.natural A.val).run y) =
          (E.natural B.val).run (m.onCarrier s y)) →
      ∀ y : Fin (V.rank (V.signature.source E.edge)) → T,
        m.onCarrier (V.signature.target E.edge) ((A.val.edge E.edge).run y) =
          (B.val.edge E.edge).run (m.onCarrier (V.signature.source E.edge) y) by
    have h := this (V.component i.1 i.2) (m.generator_component i.1 i.2)
    rw [he] at h
    exact h x
  intro s t E h y
  obtain ⟨j, rfl, rfl⟩ := E
  exact h y

/-- Recover all independent natural comparison equations from the real
Part I comparison. Generator equations come from interpreted word squares. -/
def toSemantic (m : I.ModelComparison c A B) : SemanticComparison A.val B.val where
  onCarrier := m.onCarrier
  natural := m.natural
  primitive p x := by
    obtain ⟨v, hp⟩ := (V.primitiveOwner p).exists_at
    exact m.primitive_at v ⟨p, hp⟩ x
  edge := m.raw_edge
  frame := m.frame
  fixedSort := m.fixedSort
  parameter := m.parameter

/-- Correspondence between all natural comparisons and the actual named model
diagram comparisons, at the same independent candidate endpoints. -/
def semanticEquiv : SemanticComparison A.val B.val ≃ I.ModelComparison c A B where
  toFun := ofSemantic
  invFun := toSemantic
  left_inv m := by
    apply SemanticComparison.ext
    rfl
  right_inv m := ext_carrier rfl

/-- The identity comparison fixes all carrier labels and all vertex models. -/
def id (A : SemanticObject I.generator.presentation c) : I.ModelComparison c A A :=
  ofSemantic (SemanticComparison.refl A.val)

/-- Compose independent comparisons with their vertex isomorphisms and word squares. -/
def comp {C : SemanticObject I.generator.presentation c} (f : I.ModelComparison c A B)
    (g : I.ModelComparison c B C) : I.ModelComparison c A C :=
  ofSemantic (f.toSemantic.trans g.toSemantic)

end ModelComparison

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
