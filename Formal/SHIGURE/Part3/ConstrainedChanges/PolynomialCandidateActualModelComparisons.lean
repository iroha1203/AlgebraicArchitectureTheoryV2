import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalWordPreservation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredChartComparisons

/-! # Comparisons of the original models and their interpreted state maps -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable {L : WithAuthoredCharts V k}
variable (I : L.Interpreted) (c : k →+* R)

/-- The vertex model of the same independent candidate in the complete fixed presentation. -/
abbrev ModelAt (A : SemanticObject L.presentation c) (v : Fin V.vertexCount)
    (T : Type u) [CommRing T] [Algebra R T] :=
  L.base.partILocalModel c (L.baseCandidate c A) v T

/-- Restrict a genuine structure map to the original primitives and coefficient language. -/
def primitiveReductMap {v : Fin V.vertexCount} {X Y : Structure (V.partISignature v k)}
    (f : StructureMap X Y) :
    StructureMap (V.partIPrimitiveReduct v X) (V.partIPrimitiveReduct v Y) where
  onSort := f.onSort
  total_comm
    | .inl b, x => f.total_comm (.inl b.toEnriched) x
    | .inr p, x => f.total_comm (.inr p) x
  relation_mem r := r.elim
  partial_mem r := r.elim
  partial_comm r := r.elim
  quantity_comm := f.quantity_comm

/-- An original comparison at a vertex is an isomorphism of the actual Part I models. -/
def vertexModelIso {A B : SemanticObject L.presentation c} (m : SemanticComparison A.val B.val)
    (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :
    ModelAt (L := L) c A v T ≅ ModelAt (L := L) c B v T where
  hom := ObjectProperty.homMk (partIChartComparison (T := T) c m)
  inv := ObjectProperty.homMk (partIChartComparison (T := T) c m.symm)
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply StructureMap.ext
    intro s x
    cases s with
    | none => rfl
    | some s => exact (m.onCarrier s.down.val).symm_apply_apply x
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply StructureMap.ext
    intro s x
    cases s with
    | none => rfl
    | some s => exact (m.onCarrier s.down.val).apply_symm_apply x

/-- The square compares genuine structure maps into the primitive reduct
of the model pulled back along the original word's interpretation. -/
def WordSquare {A B : SemanticObject L.presentation c} {a b : Fin V.vertexCount}
    (T : Type u) [CommRing T] [Algebra R T] (p : V.Word a b)
    (fa : ModelAt (L := L) c A a T ⟶ ModelAt (L := L) c B a T) (fb : ModelAt (L := L) c A b T ⟶ ModelAt (L := L) c B b T) :
    Prop :=
  (primitiveReductMap ((I.wordInterpretation p).pullbackStructureMap fb)).comp
      (I.primitiveWordMap c A (T := T) p) =
    (I.primitiveWordMap c B (T := T) p).comp (primitiveReductMap fa.hom)

private theorem stateCarrier_comm {A B : SemanticData V.signature R}
    (m : SemanticComparison A B) (T : Type u) [CommRing T] [Algebra R T]
    (g : Fin V.generatorCount) (s : V.PartISort (V.source g))
    (x : V.partICarrier (V.source g) T s) :
    partIComparisonCarrier (v := V.target g) m (partISortMap g s) (partIState g A s x) =
      partIState g B s (partIComparisonCarrier (v := V.source g) m s x) := by
  cases s with
  | none => rfl
  | some s => exact (V.component g s.down).comm m x

/-- The actual word's structural component commutes with the comparison on
every original sort, including the coefficient sort. -/
private theorem wordCarrier_comm {A B : SemanticObject L.presentation c}
    (m : SemanticComparison A.val B.val) (T : Type u) [CommRing T] [Algebra R T]
    {a b : Fin V.vertexCount} (p : V.Word a b) (s : V.PartISort a)
    (x : V.partICarrier a T s) :
    partIComparisonCarrier (v := b) m ((I.wordInterpretation p).onSort s)
      (I.wordCarrierMap c A p s x) =
    I.wordCarrierMap c B p s (partIComparisonCarrier (v := a) m s x) := by
  induction p with
  | nil => rfl
  | snoc g p ih =>
    exact (stateCarrier_comm m T g ((I.wordInterpretation p).onSort s)
      (I.wordCarrierMap c A p s x)).trans
        (congrArg (partIState g B.val ((I.wordInterpretation p).onSort s)) ih)

/-- The vertex isomorphisms commute with each genuine interpreted word. -/
theorem vertexModelIso_square {A B : SemanticObject L.presentation c}
    (m : SemanticComparison A.val B.val) (T : Type u) [CommRing T] [Algebra R T]
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    I.WordSquare c T p (vertexModelIso (L := L) c m a T).hom (vertexModelIso (L := L) c m b T).hom := by
  apply StructureMap.ext
  intro s x
  change partIComparisonCarrier (v := b) m ((I.wordInterpretation p).onSort s)
      ((I.wordStateMap c A p (T := T)).onSort s x) =
    (I.wordStateMap c B p (T := T)).onSort s (partIComparisonCarrier (v := a) m s x)
  rw [I.wordStateMap_onSort c A p, I.wordStateMap_onSort c B p]
  exact I.wordCarrier_comm c m T p s x

/-- A comparison can be read from the original Part I diagram. The linear
family is indexed by the original global labels. A label with empty vertex
support still has data in the rule presentation and retains its compatibility
equation here. The vertex isomorphisms supply every supported primitive square. -/
structure ModelComparison (A B : SemanticObject L.presentation c) where
  onCarrier {T : Type u} [CommRing T] [Algebra R T] (s : Fin V.carrierCount) :
    (Fin (V.rank s) → T) ≃ₗ[T] (Fin (V.rank s) → T)
  natural {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (s : Fin V.carrierCount) (x : Fin (V.rank s) → S) :
    (fun i => f (onCarrier s x i)) = onCarrier s (fun i => f (x i))
  vertex (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :
    ModelAt (L := L) c A v T ≅ ModelAt (L := L) c B v T
  coefficient (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] (x : T) :
    (vertex v T).hom.hom.onSort none x = x
  vector (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T]
      (s : V.SortAt v) (x : Fin (V.rank s.val) → T) :
    (vertex v T).hom.hom.onSort (V.vectorSort v s) x = onCarrier s.val x
  word (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    I.WordSquare c T p (vertex a T).hom (vertex b T).hom
  unplacedPrimitive {T : Type u} [CommRing T] [Algebra R T] (p : Fin V.primitiveCount)
      (absent : ¬ ∃ v, (V.primitiveOwner p).At v)
      (x : V.signature.InputCoordinate p → T) :
    onCarrier (V.output p) (fun j => (A.val.primitive p j).run x) =
      fun j => (B.val.primitive p j).run
        (fun i => onCarrier (V.input p i.1) (fun z => x ⟨i.1, z⟩) i.2)
  frame {T : Type u} [CommRing T] [Algebra R T] (f : Fin V.signature.fixedCount)
      (x : Fin (V.rank (V.signature.fixedCarrier f)) → T) :
    (B.val.frame f).run (onCarrier (V.signature.fixedCarrier f) x) = (A.val.frame f).run x
  fixedSort {T : Type u} [CommRing T] [Algebra R T] (s : Fin V.carrierCount) :
    V.signature.fixedSort s → onCarrier (T := T) s = LinearEquiv.refl T _
  parameter : A.val.parameter = B.val.parameter

namespace ModelComparison

variable {I c} {A B : SemanticObject L.presentation c}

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

/-- Interpret each comparison as a genuine family of Part I isomorphisms
with structural commutation along every written word. -/
def ofSemantic (m : SemanticComparison A.val B.val) : I.ModelComparison c A B where
  onCarrier := m.onCarrier
  natural := m.natural
  vertex := vertexModelIso (L := L) c m
  coefficient := by intros; rfl
  vector := by intros; rfl
  word := by
    intro T _ _ a b p
    exact I.vertexModelIso_square c m T p
  unplacedPrimitive p _ x := m.primitive p x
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
    | false => exact f.total_comm (.inr ⟨p, h⟩) e
    | true => exact f.quantity_comm ⟨⟨p, h⟩⟩ e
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
    (fun f : StructureMap
      (V.partIPrimitiveReduct (V.source g) (ModelAt (L := L) c A (V.source g) T).obj)
      (V.partIPrimitiveReduct (V.source g)
        ((I.wordInterpretation p).pullbackModel (ModelAt (L := L) c B (V.target g) T)).obj) =>
        f.onSort (V.vectorSort _ s) x) (m.word T p)
  change (m.vertex (V.target g) T).hom.hom.onSort (V.vectorSort _ (V.onSort g s))
      ((I.wordStateMap c A p (T := T)).onSort (V.vectorSort _ s) x) =
    (I.wordStateMap c B p (T := T)).onSort (V.vectorSort _ s)
      ((m.vertex (V.source g) T).hom.hom.onSort (V.vectorSort _ s) x) at h
  simp only [I.wordStateMap_onSort c A p, I.wordStateMap_onSort c B p, m.vector] at h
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
    classical
    by_cases h : ∃ v, (V.primitiveOwner p).At v
    · obtain ⟨v, hp⟩ := h
      exact m.primitive_at v ⟨p, hp⟩ x
    · exact m.unplacedPrimitive p h x
  edge := m.raw_edge
  frame := m.frame
  fixedSort := m.fixedSort
  parameter := m.parameter

/-- Correspondence between all natural comparisons and the actual Part I
diagram comparisons, at the same independent candidate endpoints. -/
def semanticEquiv : SemanticComparison A.val B.val ≃ I.ModelComparison c A B where
  toFun := ofSemantic
  invFun := toSemantic
  left_inv m := by
    apply SemanticComparison.ext
    rfl
  right_inv m := ext_carrier rfl

/-- The identity comparison fixes all carrier labels and all vertex models. -/
def id (A : SemanticObject L.presentation c) : I.ModelComparison c A A :=
  ofSemantic (SemanticComparison.refl A.val)

/-- Compose independent comparisons with their vertex isomorphisms and word squares. -/
def comp {C : SemanticObject L.presentation c} (f : I.ModelComparison c A B)
    (g : I.ModelComparison c B C) : I.ModelComparison c A C :=
  ofSemantic (f.toSemantic.trans g.toSemantic)

end ModelComparison

private abbrev Rules := SyntaxGroupoid (PolynomialRules.presentation L.presentation c)

private abbrev evaluated (x : Rules (L := L) c) :=
  (PolynomialRules.actualEvaluation L.presentation c).obj x

/-- Evaluate an arbitrary comparison word in the original rule quotient
as a comparison of its actual interpreted Part I diagrams, and recover the
entire original quotient arrow from that comparison. -/
def actualComparisonEquiv (x y : Rules (L := L) c) :
    (x ⟶ y) ≃ I.ModelComparison c (evaluated (L := L) c x) (evaluated (L := L) c y) where
  toFun f :=
    ModelComparison.ofSemantic ((PolynomialRules.actualEvaluation L.presentation c).map f)
  invFun m :=
    PolynomialRules.oneLetter L.presentation c x y (ObjectProperty.homMk m.toSemantic)
  left_inv f := by
    change PolynomialRules.oneLetter L.presentation c x y
      (ObjectProperty.homMk (ModelComparison.ofSemantic (I := I)
        ((PolynomialRules.actualEvaluation L.presentation c).map f)).toSemantic) = f
    rw [show (ModelComparison.ofSemantic (I := I)
      ((PolynomialRules.actualEvaluation L.presentation c).map f)).toSemantic =
        (PolynomialRules.actualEvaluation L.presentation c).map f from
      ModelComparison.semanticEquiv.left_inv _]
    exact PolynomialRules.oneLetter_evaluation L.presentation c x y f
  right_inv m := by
    apply ModelComparison.ext_carrier
    let E := PolynomialRules.ruleEvaluation L.presentation c
    let f : E.obj x ⟶ E.obj y := ObjectProperty.homMk m.toSemantic
    have h := (PolynomialRules.ruleFullyFaithful L.presentation c).map_preimage f
    change (PolynomialRules.ruleEvaluation L.presentation c).map
      (PolynomialRules.oneLetter L.presentation c x y (ObjectProperty.homMk m.toSemantic)) =
        ObjectProperty.homMk m.toSemantic at h
    change @(((PolynomialRules.ruleEvaluation L.presentation c).map
      (PolynomialRules.oneLetter L.presentation c x y
        (ObjectProperty.homMk m.toSemantic))).hom).onCarrier = @m.onCarrier
    rw [h]
    rfl

/-- Evaluation of comparison words reads the same linear maps as the literal
rule evaluator. In particular this applies before any matrix normalization. -/
theorem actualComparisonEquiv_apply {x y : Rules (L := L) c} (f : x ⟶ y) :
    I.actualComparisonEquiv c x y f =
      ModelComparison.ofSemantic
        ((PolynomialRules.actualEvaluation L.presentation c).map f) := rfl

/-- Recover the original matrix word by extracting a single label from the
naturally linear comparison of genuine diagrams. -/
theorem actualComparisonEquiv_symm_apply {x y : Rules (L := L) c}
    (m : I.ModelComparison c (evaluated (L := L) c x) (evaluated (L := L) c y)) :
    (I.actualComparisonEquiv c x y).symm m =
      PolynomialRules.oneLetter L.presentation c x y (ObjectProperty.homMk m.toSemantic) := rfl

/-- Read the resulting comparison's exact matrix label at the recovered
coefficient records of the original rule endpoints. -/
def actualComparisonMatrix {x y : Rules (L := L) c}
    (m : I.ModelComparison c (evaluated (L := L) c x) (evaluated (L := L) c y)) :
    (PolynomialRules.coefficientNormalization L.presentation c).obj x ⟶
      (PolynomialRules.coefficientNormalization L.presentation c).obj y :=
  (PolynomialRules.matrixMeaning c ((PolynomialRules.ruleEvaluation L.presentation c).obj x).obj
    ((PolynomialRules.ruleEvaluation L.presentation c).obj y).obj).symm m.toSemantic

/-- Extracting the matrix from the real diagram comparison reproduces the
label of the original rule word, even for a composite quotient arrow. -/
theorem actualComparisonMatrix_eval {x y : Rules (L := L) c} (f : x ⟶ y) :
    I.actualComparisonMatrix c (I.actualComparisonEquiv c x y f) =
      (PolynomialRules.coefficientNormalization L.presentation c).map f := rfl

/-- The full comparison, including retained global labels, preserves identity. -/
theorem actualComparison_id (x : Rules (L := L) c) :
    I.actualComparisonEquiv c x x (𝟙 x) =
      ModelComparison.id (evaluated (L := L) c x) := by
  rw [actualComparisonEquiv_apply,
    (PolynomialRules.actualEvaluation L.presentation c).map_id x]
  rfl

/-- The full comparison evaluates composition by composing both endpoint maps. -/
theorem actualComparison_comp {x y z : Rules (L := L) c} (f : x ⟶ y) (g : y ⟶ z) :
    I.actualComparisonEquiv c x z (f ≫ g) =
      (I.actualComparisonEquiv c x y f).comp (I.actualComparisonEquiv c y z g) := by
  rw [actualComparisonEquiv_apply, Functor.map_comp, actualComparisonEquiv_apply,
    actualComparisonEquiv_apply]
  apply ModelComparison.ext_carrier
  rfl

/-- The real Part I commutation square uses the actual primitive maps at
both rule endpoints and the genuine model pullback of the target isomorphism. -/
theorem actualComparison_square {x y : Rules (L := L) c} (f : x ⟶ y)
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    let m := I.actualComparisonEquiv c x y f
    (primitiveReductMap ((I.wordInterpretation p).pullbackStructureMap (m.vertex b T).hom)).comp
        (I.actualWordStateMap c x T p) =
      (I.actualWordStateMap c y T p).comp (primitiveReductMap (m.vertex a T).hom.hom) :=
  (I.actualComparisonEquiv c x y f).word T p

/-- The identity comparison word evaluates to the identity of each real model. -/
theorem actualComparison_vertex_id (x : Rules (L := L) c) (v : Fin V.vertexCount)
    (T : Type u) [CommRing T] [Algebra R T] :
    ((I.actualComparisonEquiv c x x (𝟙 x)).vertex v T).hom = 𝟙 (ModelAt (L := L) c (evaluated (L := L) c x) v T) := by
  rw [actualComparisonEquiv_apply,
    (PolynomialRules.actualEvaluation L.presentation c).map_id x]
  apply ObjectProperty.hom_ext
  apply StructureMap.ext
  intro s z
  cases s <;> rfl

/-- Composing comparison words composes the genuine Part I model maps. -/
theorem actualComparison_vertex_comp {x y z : Rules (L := L) c} (f : x ⟶ y) (g : y ⟶ z)
    (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :
    ((I.actualComparisonEquiv c x z (f ≫ g)).vertex v T).hom =
      ((I.actualComparisonEquiv c x y f).vertex v T).hom ≫
        ((I.actualComparisonEquiv c y z g).vertex v T).hom := by
  rw [actualComparisonEquiv_apply, Functor.map_comp, actualComparisonEquiv_apply,
    actualComparisonEquiv_apply]
  apply ObjectProperty.hom_ext
  apply StructureMap.ext
  intro s w
  cases s <;> rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts.Interpreted
