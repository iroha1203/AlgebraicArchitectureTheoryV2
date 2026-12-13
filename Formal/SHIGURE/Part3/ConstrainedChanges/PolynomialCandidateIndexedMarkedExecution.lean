import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor

/-! # Simultaneous named equations in the indexed locally free groupoid -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {Q : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = Q} {X : Scheme.{u}} {O : I → Type w}
  (N : Diagrams (X := X) (same := same) O) (T : OriginalTheoryIndex P Q same)

/-- Evaluate named marks of Definition 8.5 at the image of the common vertex in the execution
category. -/
private abbrev atVertex (v : Q.Vertex) := (Quotient.functor Q.NamedRelation).obj v
/-- Use a free sheaf of rank n to read all n columns of a named mark together in Definition 8.5. -/
private abbrev readPin (n : ℕ) := PolynomialCandidateNativePins.functor (Marked.freeModuleSheaf X n)

/-- The original named columns at each vertex have a specified action on
names along the index groupoid and independent values at each object. -/
structure NamedPins where
  names (n : ℕ) (v : Q.Vertex) : I ⥤ Type u
  pin (D : Σ i, O i) (n : ℕ) (v : Q.Vertex) :
    (names n v).obj D.1 → (readPin (X := X) n).obj ((N.diagram D.1 D.2).obj (atVertex v))

variable (marks : NamedPins N)

/-- Every named original pin is preserved by the same whole native
comparison. The index arrow transports only the specified original names. -/
def PreservesNamedPins {D E : Σ i, O i} (c : Comparison N T D E) : Prop :=
  ∀ (n : ℕ) (v : Q.Vertex) (p : (marks.names n v).obj D.1),
    (readPin (X := X) n).map (c.whole.hom.app (atVertex v)) (marks.pin D n v p) =
      marks.pin E n v ((marks.names n v).map c.index p)

namespace PreservesNamedPins

variable {N T marks} {D E F : Σ i, O i}

/-- Native identities fix all the original names and their actual pins. -/
theorem refl (D : Σ i, O i) :
    PreservesNamedPins N T marks (Comparison.refl D) := by
  intro n v p
  change (readPin (X := X) n).map (𝟙 _) (marks.pin D n v p) =
    marks.pin D n v ((marks.names n v).map (𝟙 D.1) p)
  rw [(readPin (X := X) n).map_id, (marks.names n v).map_id]
  rfl

/-- Every named pin is preserved by composing the same native arrows
and using the actual composite action on original names. -/
theorem trans {a : Comparison N T D E} {b : Comparison N T E F}
    (ha : PreservesNamedPins N T marks a) (hb : PreservesNamedPins N T marks b) :
    PreservesNamedPins N T marks (a.trans b) := by
  intro n v p
  change (readPin (X := X) n).map (a.whole.hom.app (atVertex v) ≫ b.whole.hom.app (atVertex v))
      (marks.pin D n v p) = marks.pin F n v ((marks.names n v).map (a.index ≫ b.index) p)
  rw [Functor.map_comp, Functor.map_comp]
  change (readPin (X := X) n).map (b.whole.hom.app (atVertex v))
      ((readPin (X := X) n).map (a.whole.hom.app (atVertex v)) (marks.pin D n v p)) =
    marks.pin F n v ((marks.names n v).map b.index ((marks.names n v).map a.index p))
  rw [ha n v p, hb n v]

/-- Invert a functorial point equation to prove closure of the marked comparisons of Definition 8.5
under inversion. -/
private theorem inverse_pin {C : Type*} [Category* C] (F : C ⥤ Type u)
    {A B : C} (e : A ≅ B) (x : F.obj A) (y : F.obj B) (h : F.map e.hom x = y) :
    F.map e.inv y = x :=
  (congrArg (F.map e.inv) h).symm.trans (congrFun (F.mapIso e).hom_inv_id x)

/-- The inverse of the same whole native comparison preserves each
original named pin along the inverse action on its name. -/
theorem symm {a : Comparison N T D E} (ha : PreservesNamedPins N T marks a) :
    PreservesNamedPins N T marks a.symm := by
  intro n v p
  let f := (marks.names n v).mapIso (asIso a.index)
  let e := a.whole.app (atVertex v)
  have original := ha n v (f.inv p)
  have restored : f.hom (f.inv p) = p := congrFun f.inv_hom_id p
  have inverted := inverse_pin (readPin (X := X) n) e _ _ (original.trans (congrArg (marks.pin E n v) restored))
  change (readPin (X := X) n).map e.inv (marks.pin E n v p) =
    marks.pin D n v ((marks.names n v).map (Groupoid.inv a.index) p)
  rw [Groupoid.inv_eq_inv]
  exact inverted

end PreservesNamedPins

/-- All actual indexed comparisons that preserve the complete prescribed
family of named pins form a groupoid under the same native operations. -/
def markedGroupoid : Groupoid (Σ i, O i) where
  Hom D E := {c : Comparison N T D E // PreservesNamedPins N T marks c}
  id D := ⟨Comparison.refl D, PreservesNamedPins.refl D⟩
  comp a b := ⟨a.val.trans b.val, PreservesNamedPins.trans a.property b.property⟩
  id_comp a := Subtype.ext (Comparison.ext (Category.id_comp _) (Iso.refl_trans a.val.whole))
  comp_id a := Subtype.ext (Comparison.ext (Category.comp_id _) (Iso.trans_refl a.val.whole))
  assoc a b c := Subtype.ext (Comparison.ext (Category.assoc _ _ _)
    (Iso.trans_assoc a.val.whole b.val.whole c.val.whole))
  inv a := ⟨a.val.symm, PreservesNamedPins.symm a.property⟩
  inv_comp a := Subtype.ext (Comparison.ext (Groupoid.inv_comp a.val.index) (Iso.symm_self_id a.val.whole))
  comp_inv a := Subtype.ext (Comparison.ext (Groupoid.comp_inv a.val.index) (Iso.self_symm_id a.val.whole))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
