import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedTheory

/-! # Original generator theory squares across the two shape identifications -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedOriginalDiagrams

/-- Transport a generator with both endpoints along equal presentations for the Definition 8.5 index
square. -/
private abbrev edgeOfEq {A B : FiniteDiagramPresentation.{u}} (h : A = B) (e : A.Edge) : B.Edge :=
  let ρ := PolynomialCandidateCommonShape.quiverOfEq h
  ⟨ρ.obj e.1, ρ.obj e.2.1, ρ.map e.2.2⟩

/-- Use both shape equalities to apply the Definition 8.5 index square at one common generator. -/
private theorem comparedEdgeAtCommon {A B S : FiniteDiagramPresentation.{u}}
    (a : A = S) (b : B = S) (e : A.Edge) :
    edgeOfEq b (edgeOfEq (a.trans b.symm) e) = edgeOfEq a e := by
  cases a
  cases b
  rcases e with ⟨s, t, e⟩
  rfl

variable {k : Type u} [CommRing k]

/-- Recover the original interpretation in a Definition 8.5 square by identifying a transported edge
and its endpoints. -/
private theorem originalTheoryEdge_atShape (P : PolynomialDiagramSpec k)
    {W : FiniteDiagramPresentation.{u}}
    (h : P.shape = W) (e : P.shape.Edge) {f : W.Edge} (hf : edgeOfEq h e = f) :
    theoryEdgeAtShape P W h f =
      eqToHom ((congrArg (fun f : W.Edge => theoryAtShape P W h f.1) hf).symm.trans
        (originalTheory_atShape P h e.1)) ≫
      ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation e)) ≫
      eqToHom ((congrArg (fun f : W.Edge => theoryAtShape P W h f.2.1) hf).symm.trans
        (originalTheory_atShape P h e.2.1)).symm := by
  subst f
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Move the four endpoint identifications of a commuting square onto the Definition 8.5 vertex
comparisons. -/
private theorem conjugateTheorySquare {C : Type*} [Category* C]
    {A B A' B' U V U' V' : C}
    (a : U = A) (b : V = B) (a' : U' = A') (b' : V' = B')
    (i : A ⟶ B) (j : A' ⟶ B') (l : U ⟶ U') (r : V ⟶ V')
    (square : (eqToHom a ≫ i ≫ eqToHom b.symm) ≫ r =
      l ≫ (eqToHom a' ≫ j ≫ eqToHom b'.symm)) :
    i ≫ (eqToHom b.symm ≫ r ≫ eqToHom b') =
      (eqToHom a.symm ≫ l ≫ eqToHom a') ≫ j := by
  cases a
  cases b
  cases a'
  cases b'
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using square

variable {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalTheoryIndex P S same)
    {i j : I} (φ : i ⟶ j) (e : (P i).shape.Edge)

/-- Select the target generator via the two shape equalities for the Definition 8.5 interpretation
square. -/
private abbrev comparedEdge := edgeOfEq ((same i).trans (same j).symm) e

/-- The original naturality of the two specified vertex theory isomorphisms
is exactly the generator theory square used by the whole matrix Hom. -/
theorem originalIndexGeneratorSquare :
    Theory.ofInterpretation ((P i).interpretation e) ≫ (originalIndexVertexTheoryIso J φ e.2.1).hom =
      (originalIndexVertexTheoryIso J φ e.1).hom ≫
        Theory.ofInterpretation ((P j).interpretation (comparedEdge (same := same) (j := j) e)) := by
  let f := edgeOfEq (same i) e
  let other := comparedEdge (same := same) (j := j) e
  have left := originalTheoryEdge_atShape (P i) (same i) e (f := f) rfl
  have right := originalTheoryEdge_atShape (P j) (same j) other (f := f)
    (comparedEdgeAtCommon (same i) (same j) e)
  have square := (J.square φ f).symm
  rw [left, right] at square
  have original := conjugateTheorySquare
    (originalTheory_atShape (P i) (same i) e.1)
    (originalTheory_atShape (P i) (same i) e.2.1)
    (targetTheory_atShape (same := same) (j := j) e.1)
    (targetTheory_atShape (same := same) (j := j) e.2.1)
    (ObjectProperty.homMk (Theory.ofInterpretation ((P i).interpretation e)))
    (ObjectProperty.homMk (Theory.ofInterpretation ((P j).interpretation other)))
    (J.map φ f.1) (J.map φ f.2.1) square
  exact congrArg (fun h => h.hom) original

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
