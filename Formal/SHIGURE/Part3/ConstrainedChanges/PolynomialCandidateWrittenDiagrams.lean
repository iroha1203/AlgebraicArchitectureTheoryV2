import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTypedPresentation
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Generating path and translation relations from the written diagram

The primitive declarations determine the quiver. A path compiles by applying
each of its named arrows; a relation contributes a typed equation with one
vector variable. The independent semantic interpretation factors through the
category presented by these parallel paths. A preservation square is built from
the translated target term and the words on its input and output sorts.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open CategoryTheory
open SHIGURE.SemanticChanges
open PolynomialDiagramSchema

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- A vertex of the unfolded typed diagram, including its external fixed copies. -/
structure Vertex (D : DiagramSignature) where
  sort : Fin D.typedShape.sortCount

/-- The finitely many named arrows of the diagram, with their exact endpoints. -/
inductive Edge (D : DiagramSignature) : Vertex D → Vertex D → Type
  | named (e : Fin D.typedShape.arrowCount) :
      Edge D ⟨D.typedShape.source e⟩ ⟨D.typedShape.target e⟩

/-- The written names supply the edges of the finite presentation. -/
instance vertexQuiver : Quiver (Vertex D) where Hom := Edge D

/-- Apply one typed arrow to a well-sorted expression. -/
def edgeTerm {q : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount} {a b : Vertex D}
    (e : Edge D a b) : D.typedShape.Term k Γ a.sort → D.typedShape.Term k Γ b.sort :=
  match e with | .named i => fun t => .arrow i t

/-- Compile freely composed named arrows without asking for a coordinate residual. -/
def pathTerm {q : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount} {a : Vertex D}
    (t : D.typedShape.Term k Γ a.sort) : {b : Vertex D} → Quiver.Path a b → D.typedShape.Term k Γ b.sort
  | _, .nil => t
  | _, .cons p e => edgeTerm e (pathTerm t p)

/-- Replacing every variable by its typed image implements the input side of a translation square. -/
def substitute {q r : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount} {Δ : Fin r → Fin D.typedShape.sortCount}
    (values : ∀ i, D.typedShape.Term k Δ (Γ i)) :
    ∀ {s}, D.typedShape.Term k Γ s → D.typedShape.Term k Δ s
  | _, .variable i => values i
  | _, .primitive f t => .primitive f (fun i => substitute values (t i))
  | _, .arrow e t => .arrow e (substitute values t)
  | _, .zero s => .zero s
  | _, .add t u => .add (substitute values t) (substitute values u)
  | _, .smul a t => .smul a (substitute values t)

/-- One fixed typed translation of a primitive at a generating diagram arrow. -/
structure Preservation (D : DiagramSignature) (k : Type u) where
  primitive : Fin D.primitiveCount
  targetInput : Fin (D.arity primitive) → Vertex D
  targetOutput : Vertex D
  inputPath : ∀ i, Quiver.Path (⟨D.originalSort (D.input primitive i)⟩ : Vertex D) (targetInput i)
  outputPath : Quiver.Path (⟨D.originalSort (D.output primitive)⟩ : Vertex D) targetOutput
  translated : D.typedShape.Term k (fun i => (targetInput i).sort) targetOutput.sort

/-- The preservation equation is the image of the original primitive on the left
and the actual translated term with transported arguments on the right. -/
def Preservation.equation (p : Preservation D k) : TypedDiagramEquation D k where
  variableCount := D.arity p.primitive
  lawContext i := D.originalSort (D.input p.primitive i)
  output := p.targetOutput.sort
  left := pathTerm (.primitive p.primitive (fun i => .variable i)) p.outputPath
  right := substitute (fun i => pathTerm (.variable i) (p.inputPath i)) p.translated

/-- A parallel pair of words declared equal in the indexing category. -/
structure Parallel (D : DiagramSignature) where
  source : Vertex D
  target : Vertex D
  lhs : Quiver.Path source target
  rhs : Quiver.Path source target

/-- The written path relation applied to a single generic vector. -/
def Parallel.equation (p : Parallel D) : TypedDiagramEquation D k where
  variableCount := 1
  lawContext _ := p.source.sort
  output := p.target.sort
  left := pathTerm (.variable 0) p.lhs
  right := pathTerm (.variable 0) p.rhs

/-- A finite diagram written in original typed Laws, translations and parallel paths. -/
structure Display (D : DiagramSignature) (k : Type u) [CommRing k] where
  kind : Fin D.primitiveCount → Bool
  lawCount : ℕ
  law : Fin lawCount → TypedDiagramEquation D k
  translationCount : ℕ
  translation : Fin translationCount → Preservation D k
  pathCount : ℕ
  path : Fin pathCount → Parallel D
  additionalCount : ℕ
  additional : Fin additionalCount → MvPolynomial D.Slot k
  unitCount : ℕ
  units : Fin unitCount → MvPolynomial D.Slot k

/-- Generate all three types of equation before lowering their independent coordinate blocks. -/
def Display.schema (L : Display D k) : PolynomialDiagramSchema D k where
  quantityKind := L.kind
  lawCount := L.lawCount + (L.translationCount + L.pathCount)
  law := Fin.addCases L.law (Fin.addCases (fun i => (L.translation i).equation)
    (fun j => (L.path j).equation))
  additionalCount := L.additionalCount
  additional := L.additional
  unitCount := L.unitCount
  unitPolynomial := L.units

/-- Relations in the actual path category are just the finitely many written parallel pairs. -/
inductive Display.Rel (L : Display D k) : HomRel (Paths (Vertex D))
  | written (j : Fin L.pathCount) : Display.Rel L
      (X := (Paths.of (Vertex D)).obj (L.path j).source)
      (Y := (Paths.of (Vertex D)).obj (L.path j).target)
      (L.path j).lhs (L.path j).rhs

/-- The original state and fixed arrows evaluate to linear maps on the chosen algebra. -/
def arrowModel (A : SemanticData D R) (T : Type u) [CommRing T] [Algebra R T] :
    Vertex D ⥤q ModuleCat T where
  obj v := ModuleCat.of T (Fin (D.typedShape.rank v.sort) → T)
  map := fun e => match e with | .named i => ModuleCat.ofHom (A.typedArrow (D.typedArrowEquiv.symm i)).run

/-- Compiling and then evaluating a path gives the action of the free functor on that path. -/
theorem eval_pathTerm (A : SemanticData D R) (c : k →+* R)
    {T : Type u} [CommRing T] [Algebra R T]
    {q : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount}
    (x : ∀ i, Fin (D.typedShape.rank (Γ i)) → T) {a b : Vertex D}
    (t : D.typedShape.Term k Γ a.sort) (p : Quiver.Path a b) :
    A.evalTyped c x (pathTerm t p) = (Paths.lift (arrowModel A T)).map p (A.evalTyped c x t) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    cases e with
    | named i =>
      change (A.typedArrow _).run (A.evalTyped c x (pathTerm t p)) = (A.typedArrow _).run _
      rw [ih]
      rfl

/-- The independent admissible record interprets the presented category itself.
Soundness follows from the generated path equations at arbitrary vectors. -/
def Display.diagram (L : Display D k) (v : FixedValues D k) (c : k →+* R)
    (A : SemanticObject (L.schema.generatedPresentation v) c)
    (T : Type u) [CommRing T] [Algebra R T] :
    CategoryTheory.Quotient L.Rel ⥤ ModuleCat T :=
  CategoryTheory.Quotient.lift L.Rel (Paths.lift (arrowModel A.val T)) (by
    intro a b p q h
    cases h with
    | written j =>
      obtain ⟨hl, _⟩ := (L.schema.generated_equations_iff v c A.val).mp A.property.2.1
      let pathIndex := Fin.natAdd L.lawCount (Fin.natAdd L.translationCount j)
      have lawAtPath : L.schema.law pathIndex = (L.path j).equation := by
        calc
          _ = Fin.addCases (fun i => (L.translation i).equation) (fun i => (L.path i).equation)
                (Fin.natAdd L.translationCount j) :=
            Fin.addCases_right (motive := fun _ => TypedDiagramEquation D k)
              (left := L.law)
              (right := Fin.addCases (fun i => (L.translation i).equation) (fun i => (L.path i).equation))
              (Fin.natAdd L.translationCount j)
          _ = _ := Fin.addCases_right (motive := fun _ => TypedDiagramEquation D k)
            (left := fun i => (L.translation i).equation) (right := fun i => (L.path i).equation) j
      let holds (e : TypedDiagramEquation D k) : Prop :=
        ∀ x : ∀ i, Fin (D.typedShape.rank (e.lawContext i)) → T,
          A.val.evalTyped c x e.left = A.val.evalTyped c x e.right
      have written : holds (L.path j).equation :=
        Eq.mp (congrArg holds lawAtPath) (hl T pathIndex)
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simpa only [Parallel.equation, eval_pathTerm, SemanticData.evalTyped] using written (fun _ => x))

/-- On a named generator the descended diagram is the given natural linear map. -/
theorem Display.diagram_named (L : Display D k) (v : FixedValues D k) (c : k →+* R)
    (A : SemanticObject (L.schema.generatedPresentation v) c)
    (T : Type u) [CommRing T] [Algebra R T] (i : Fin D.typedShape.arrowCount) :
    (L.diagram v c A T).map ((CategoryTheory.Quotient.functor L.Rel).map
      ((Paths.of (Vertex D)).map (Edge.named i))) =
        ModuleCat.ofHom (A.val.typedArrow (D.typedArrowEquiv.symm i)).run :=
  Paths.lift_toPath (arrowModel A.val T) (Edge.named i)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
