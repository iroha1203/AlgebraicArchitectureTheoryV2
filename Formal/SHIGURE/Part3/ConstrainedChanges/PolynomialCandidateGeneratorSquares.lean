import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation

/-! # Direct, simultaneous input substitution in the generator preservation squares -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
open CategoryTheory
open SHIGURE.SemanticChanges
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- Evaluation of typed simultaneous substitution agrees with evaluation at the values of the
substituted arguments. -/
theorem eval_substitute (A : SemanticData D R) (c : k →+* R)
    {T : Type u} [CommRing T] [Algebra R T]
    {q r : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount} {Δ : Fin r → Fin D.typedShape.sortCount}
    (x : ∀ i, Fin (D.typedShape.rank (Δ i)) → T)
    (args : ∀ i, D.typedShape.Term k Δ (Γ i)) {s} (t : D.typedShape.Term k Γ s) :
    A.evalTyped c x (substitute args t) = A.evalTyped c (fun i => A.evalTyped c x (args i)) t := by
  induction t with
  | «variable» i => rfl
  | primitive f ts ih => simp only [substitute, SemanticData.evalTyped, ih]
  | arrow e t ih => simp only [substitute, SemanticData.evalTyped, ih]
  | zero s => rfl
  | add a b ha hb => simp only [substitute, SemanticData.evalTyped, ha, hb]
  | smul a b hb => simp only [substitute, SemanticData.evalTyped, hb]

/-- Independent all-algebra preservation. The output generator carries the
source primitive value to the target term evaluated at the transported inputs. -/
def Preservation.NaturalSquare (p : Preservation D k) (c : k →+* R) (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T]
    (x : ∀ i, Fin (D.typedShape.rank (D.originalSort (D.input p.primitive i))) → T),
    (Paths.lift (arrowModel A T)).map p.outputPath
      (fun j => (A.primitive p.primitive (Fin.cast (D.typedRank_original _) j)).run
        (fun i => x i.1 ((D.typedInputEquiv p.primitive) i).2)) =
      A.evalTyped c (fun i => (Paths.lift (arrowModel A T)).map (p.inputPath i) (x i)) p.translated

/-- The written preservation equation holds exactly when its natural square commutes on every test
algebra. -/
theorem Preservation.equation_iff (p : Preservation D k) (c : k →+* R) (A : SemanticData D R) :
    EquationHolds c A p.equation ↔ p.NaturalSquare c A := by
  unfold EquationHolds Preservation.NaturalSquare
  simp only [Preservation.equation, eval_pathTerm, eval_substitute, SemanticData.evalTyped]
  rfl

/-- The generated presentation tests the source operation of every original
generator at independent inputs of arbitrary coefficient algebras. -/
theorem VertexSignatures.Declarations.all_generator_squares {V : VertexSignatures}
    (L : V.Declarations k) (c : k →+* R) (A : SemanticObject L.presentation c)
    (g : Fin V.generatorCount) (p : V.PrimitiveAt (V.source g)) :
    V.TargetSquare ⟨g,p⟩ (L.translation ⟨g,p⟩) c A.val :=
  ((L.semantic_iff c A.val).mp A.property).1.preservation ⟨g,p⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
