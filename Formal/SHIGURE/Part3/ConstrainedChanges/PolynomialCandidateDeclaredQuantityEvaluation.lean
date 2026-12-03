import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantitySyntax

/-! # Evaluation of the same written primitive names in every independent diagram

The source interpretation takes a dependent tuple of actual vectors in the
original carriers. Both ordinary operators and quantities call the original
natural operation on its full declared arity.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
open CategoryTheory
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]
variable {n : ℕ} {Γ : Fin n → Fin D.carrierCount} {kind : Fin D.primitiveCount → Bool}

/-- Rename only the finite coordinate indices of the original tuple. -/
def number {T : Type u} (x : ∀ i, Fin (D.rank (Γ i)) → T) :
    ∀ i, Fin (D.typedShape.rank (D.originalSort (Γ i))) → T :=
  fun i j => x i (Fin.cast (D.typedRank_original (Γ i)) j)

/-- Direct source interpretation on the original independent diagram point. -/
def Word.run (c : k →+* R) (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.rank (Γ i)) → T) :
    ∀ {s}, Word D k kind Γ s → Fin (D.rank s) → T
  | _, .var i => x i
  | _, .app f args => fun j => (A.primitive f.val j).run (fun i => (args i.1).run c A x i.2)
  | _, .zero _ => 0
  | _, .plus a b => a.run c A x + b.run c A x
  | _, .scale a t => algebraMap R T (c a) • t.run c A x

/-- The diagram evaluator applies the same symbols to the same ordered inputs. -/
theorem Word.typed_eval {s} (e : Word D k kind Γ s) (c : k →+* R) (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.rank (Γ i)) → T)
    (j : Fin (D.typedShape.rank (D.originalSort s))) :
    A.evalTyped c (number x) e.typed j = e.run c A x (Fin.cast (D.typedRank_original s) j) := by
  induction e with
  | var i => rfl
  | app f args ih =>
    change (A.primitive f.val _).run _ = (A.primitive f.val _).run _
    apply congrArg (A.primitive f.val _).run
    funext i
    exact ih i.1 ((D.typedInputEquiv f.val) i).2
  | zero _ => rfl
  | plus a b ha hb => exact congrArg₂ (· + ·) (ha j) (hb j)
  | scale a t ht => exact congrArg (fun z => algebraMap R T (c a) * z) (ht j)

/-- Interpret the source scalar tree by its original ring operations and actual quantity applications. -/
def Source.run (c : k →+* R) (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.rank (Γ i)) → T) :
    Source D k kind Γ → T
  | .scalar a => algebraMap R T (c a)
  | .quantity p args => (A.primitive p.val.1 p.val.2).run (fun i => (args i.1).run c A x i.2)
  | .add a b => a.run c A x + b.run c A x
  | .mul a b => a.run c A x * b.run c A x
  | .neg a => -a.run c A x

/-- The final scalar compiler reads every nested ordinary primitive from this diagram point,
as well as the named quantity at the root of each application. -/
theorem Source.formula_eval (e : Source D k kind Γ) (c : k →+* R) (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.rank (Γ i)) → T) :
    ScalarFormula.eval c A (number x) e.formula = e.run c A x := by
  induction e with
  | scalar a => rfl
  | quantity p args =>
    change (A.primitive p.val.1 _).run _ = (A.primitive p.val.1 p.val.2).run _
    apply congrArg (A.primitive p.val.1 p.val.2).run
    funext i
    exact (args i.1).typed_eval c A x ((D.typedInputEquiv p.val.1) i).2
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => simp only [Source.formula, ScalarFormula.eval, Source.run, map_neg, map_one, neg_one_mul, ha]

/-- The native declaration is imposed on every original vector tuple in every coefficient algebra. -/
def Law.Holds (l : Law D k kind) (c : k →+* R) (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.rank (l.ctx i)) → T),
    l.lhs.run c A x = l.rhs.run c A x

/-- The row in the existing scalar-Law assembly is precisely the original declared equation. -/
theorem Law.compile_holds_iff (l : Law D k kind) (c : k →+* R) (A : SemanticData D R) :
    l.compile.Holds c A ↔ l.Holds c A := by
  constructor
  · intro h T _ _ x
    have eqn := h T (number x)
    simpa only [Law.compile, Source.formula_eval] using eqn
  · intro h T _ _ y
    let x (i : Fin l.count) (j : Fin (D.rank (l.ctx i))) :=
      y i (Fin.cast (D.typedRank_original (l.ctx i)).symm j)
    have hy : number (D := D) (Γ := l.ctx) x = y := by funext i j; rfl
    change ScalarFormula.eval c A y l.lhs.formula = ScalarFormula.eval c A y l.rhs.formula
    rw [← hy, Source.formula_eval, Source.formula_eval]
    exact h T x

/-- Covariance follows for every ambient comparison, without requiring source operations to be frozen. -/
theorem Law.holds_of_comparison (l : Law D k kind) {P : Presentation D k} {c : k →+* R}
    {A B : SemanticObject P c} (g : A ⟶ B) (h : l.Holds c A.val) : l.Holds c B.val :=
  (l.compile_holds_iff c B.val).mp
    (l.compile.holds_of_comparison g ((l.compile_holds_iff c A.val).mpr h))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
