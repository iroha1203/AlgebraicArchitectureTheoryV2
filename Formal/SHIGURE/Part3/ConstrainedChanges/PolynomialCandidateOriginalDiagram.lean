import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIStateMaps
import Mathlib.CategoryTheory.Products.Basic

/-! # The theory and the candidate's sorted states on the original index

The fixed interpretations send the declared relations to mutual derivability
in Part I. The candidate sends them to equal composites of the actual
state maps by the generated path residuals. Both use the same quotient of
the original vertex graph. The sorted carrier diagram retains the sort tag
in the disjoint union of the finite free carriers.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open CategoryTheory

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

/-- The sorted states of the candidate at the original vertex, without added frame vertices. -/
abbrev VertexStates (S : Type u) (a : Fin V.vertexCount) :=
  Σ s : V.SortAt a, Fin (V.signature.typedShape.rank (V.signature.originalSort s.val)) → S

/-- A generator acts by its actual sort map and the corresponding evaluated state component. -/
def stateEdges (A : SemanticData V.signature R) (S : Type u) [CommRing S] [Algebra R S] :
    IndexVertex V ⥤q Type u where
  obj a := VertexStates S a.val
  map e := match e with
    | .named g => asHom (fun x =>
        ⟨V.onSort g x.1, (Paths.lift (arrowModel A S)).map (V.statePath g x.1) x.2⟩)

/-- A written word evaluates at the successive sorts of the same candidate. -/
theorem statePath_apply (A : SemanticData V.signature R) {S : Type u} [CommRing S] [Algebra R S]
    {a b : Fin V.vertexCount} (p : V.Word a b) (s : V.SortAt a)
    (x : Fin (V.signature.typedShape.rank (V.signature.originalSort s.val)) → S) :
    (Paths.lift (stateEdges A S)).map p.indexPath ⟨s, x⟩ =
      ⟨p.onSort s, (Paths.lift (arrowModel A S)).map (p.sortPath s) x⟩ := by
  induction p with
  | nil => rfl
  | snoc g p ih =>
    rw [Word.indexPath, Paths.lift_cons]
    change (stateEdges A S).map (IndexEdge.named g)
      ((Paths.lift (stateEdges A S)).map p.indexPath ⟨s, x⟩) = _
    rw [ih]
    change
      (⟨V.onSort g (p.onSort s), (Paths.lift (arrowModel A S)).map (V.statePath g (p.onSort s))
        ((Paths.lift (arrowModel A S)).map (p.sortPath s) x)⟩ : VertexStates (V := V) S (V.target g)) =
      (⟨V.onSort g (p.onSort s), (Paths.lift (arrowModel A S)).map
        (p.sortPath s ≫ V.statePath g (p.onSort s)) x⟩ : VertexStates (V := V) S (V.target g))
    rw [CategoryTheory.Functor.map_comp]
    all_goals rfl

private theorem castPath_apply_heq
    (A : SemanticData V.signature R) {S : Type u} [CommRing S] [Algebra R S]
    {a : Vertex V.signature} {b : Fin V.vertexCount} {s t : V.SortAt b} (h : s = t)
    (p : Quiver.Path a ⟨V.signature.originalSort s.val⟩)
    (x : Fin (V.signature.typedShape.rank a.sort) → S) :
    HEq ((Paths.lift (arrowModel A S)).map
      (h ▸ p : Quiver.Path a ⟨V.signature.originalSort t.val⟩) x)
      ((Paths.lift (arrowModel A S)).map p x) := by
  cases h
  rfl

namespace Declarations

variable (L : Declarations V k) (c : k →+* R) (A : SemanticObject L.presentation c)

/-- Every relation on states comes from the tested residual for that original word and sort. -/
theorem statePaths_respect (S : Type u) [CommRing S] [Algebra R S]
    {a b : Paths (IndexVertex V)} {p q : a ⟶ b} (h : IndexRel L.relation p q) :
    (Paths.lift (stateEdges A.val S)).map p = (Paths.lift (stateEdges A.val S)).map q := by
  cases h with
  | written i =>
    apply ConcreteCategory.hom_ext (C := Type u)
    rintro ⟨s, x⟩
    let r := L.relation i
    change (Paths.lift (stateEdges A.val S)).map r.lhs.indexPath ⟨s, x⟩ =
      (Paths.lift (stateEdges A.val S)).map r.rhs.indexPath ⟨s, x⟩
    refine (statePath_apply A.val r.lhs s x).trans
      (Eq.trans ?_ (statePath_apply A.val r.rhs s x).symm)
    let w := r.expand s
    let xs (_ : Fin 1) : Fin (V.signature.typedShape.rank w.source.sort) → S := x
    have residual := ((L.semantic_iff c A.val).mp A.property).1.equations.paths ⟨i,s⟩ S xs
    change A.val.evalTyped c xs (pathTerm (.variable 0) w.lhs) =
      A.val.evalTyped c xs (pathTerm (.variable 0) w.rhs) at residual
    rw [eval_pathTerm, eval_pathTerm] at residual
    have states : (Paths.lift (arrowModel A.val S)).map w.lhs x =
        (Paths.lift (arrowModel A.val S)).map w.rhs x := residual
    apply Sigma.ext (r.targetSort s)
    exact (heq_of_eq states).trans
      (castPath_apply_heq A.val (r.targetSort s).symm (r.rhs.sortPath s) x)

/-- The candidate's sorted state maps descend to the original presented small category. -/
def originalStateDiagram (S : Type u) [CommRing S] [Algebra R S] :
    IndexCategory L.relation ⥤ Type u :=
  CategoryTheory.Quotient.lift (IndexRel L.relation) (Paths.lift (stateEdges A.val S))
    (fun _ _ _ _ h => L.statePaths_respect c A S h)

namespace InterpretedDiagram

variable (I : InterpretedDiagram (V := V) (k := k))

/-- The fixed theory action associated to the same input as the polynomial candidate presentation. -/
def originalTheoryDiagram : IndexCategory I.declarations.relation ⥤ SHIGURE.Theory.{u} :=
  theoryDiagram I.declarations.partILocalTheory
    (fun g => I.declarations.partIInterpretation g (I.charts g) (I.derivations g))
    I.declarations.relation I.theoryRelations

/-- The composite theory interpretation sends the original source sort to
the same target sort as the composed candidate's state map. -/
theorem composeInterpretation_onSort {a b : Fin V.vertexCount} (p : V.Word a b) (s : V.SortAt a) :
    (composeInterpretation I.declarations.partILocalTheory
      (fun g => I.declarations.partIInterpretation g (I.charts g) (I.derivations g)) p).onSort
      (V.vectorSort a s) = V.vectorSort b (p.onSort s) := by
  induction p with
  | nil => rfl
  | snoc g p ih =>
    exact congrArg (partISortMap g) ih

/-- The fixed theory and actual candidate states both evaluate on the original quotient, at every test algebra. -/
def actualIndexDiagram (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation I.declarations.presentation c))
    (S : Type u) [CommRing S] [Algebra R S] :
    IndexCategory I.declarations.relation ⥤ SHIGURE.Theory.{u} × Type u :=
  I.originalTheoryDiagram.prod' (I.declarations.originalStateDiagram c
    ((PolynomialRules.actualEvaluation I.declarations.presentation c).obj x) S)

/-- The theory component of the actual diagram retains the written composite. -/
theorem actualIndexDiagram_theory (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation I.declarations.presentation c))
    (S : Type u) [CommRing S] [Algebra R S] {a b : Fin V.vertexCount} (p : V.Word a b) :
    ((I.actualIndexDiagram c x S).map
      ((CategoryTheory.Quotient.functor (IndexRel I.declarations.relation)).map p.indexPath)).1 =
      SHIGURE.Theory.ofInterpretation (composeInterpretation I.declarations.partILocalTheory
        (fun g => I.declarations.partIInterpretation g (I.charts g) (I.derivations g)) p) :=
  theoryDiagram_map_word _ _ _ I.theoryRelations p

/-- The state component of the same diagram uses all the original state matrices. -/
theorem actualIndexDiagram_states (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation I.declarations.presentation c))
    (S : Type u) [CommRing S] [Algebra R S] {a b : Fin V.vertexCount} (p : V.Word a b)
    (s : V.SortAt a) (y : Fin (V.signature.typedShape.rank (V.signature.originalSort s.val)) → S) :
    let A := ((PolynomialRules.actualEvaluation I.declarations.presentation c).obj x).val
    ((I.actualIndexDiagram c x S).map
      ((CategoryTheory.Quotient.functor (IndexRel I.declarations.relation)).map p.indexPath)).2 ⟨s, y⟩ =
      ⟨p.onSort s, (Paths.lift (arrowModel A S)).map (p.sortPath s) y⟩ :=
  statePath_apply _ p s y

end InterpretedDiagram
end Declarations
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
