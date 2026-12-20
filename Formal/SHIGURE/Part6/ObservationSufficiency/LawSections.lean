import Formal.SHIGURE.Part6.ObservationSufficiency.Sections

/-! # Reading a Law on its joint input set

Construction 20.1 and Proposition 20.2 use the ordered equation and the
graph domains of Part I. The two sides need no ring operations.

## Implementation notes

We require the chosen input to lie in the joint input set, even for a
Law that has not been imposed. The ring map is needed only to transport
the difference. The equation itself is used only for the zero reading.
-/

open CategoryTheory
universe u v w
namespace SHIGURE.Query

variable {σ : Signature.{u}} {U : Type v}

section Values
variable [Category.{w} U] (A : U ⥤ Structure σ) (e : OrderedEquation σ)
  (x : ∀ i, e.jointInputs (A.obj i))
  (hx : ∀ {i j} (f : i ⟶ j), e.mapInput (show StructureMap _ _ from A.map f) (x i) = x j)

/-- The left side evaluated at the selected joint inputs. -/
noncomputable def leftValue : (states A e.result).sections :=
  ⟨fun i => e.leftValue (A.obj i) (x i), by
    intro i j f
    let φ : StructureMap (A.obj i) (A.obj j) := A.map f
    exact (φ.eval_get_map e.left (x i).val (x i).property.2.1).trans
      (congrArg (e.leftValue (A.obj j)) (hx f))⟩

/-- The left reading uses exactly the chosen input. -/
@[simp]
theorem leftValue_apply (i : U) :
    (leftValue A e x hx).val i = e.leftValue (A.obj i) (x i) := rfl

/-- The right side evaluated at the very same inputs. -/
noncomputable def rightValue : (states A e.result).sections :=
  ⟨fun i => e.rightValue (A.obj i) (x i), by
    intro i j f
    let φ : StructureMap (A.obj i) (A.obj j) := A.map f
    exact (φ.eval_get_map e.right (x i).val (x i).property.2.2).trans
      (congrArg (e.rightValue (A.obj j)) (hx f))⟩

/-- The right reading uses exactly the chosen input. -/
@[simp]
theorem rightValue_apply (i : U) :
    (rightValue A e x hx).val i = e.rightValue (A.obj i) (x i) := rfl

variable [∀ i, CommRing ((A.obj i).carrier e.result)]
  (ρ : ∀ {i j}, (i ⟶ j) → (A.obj i).carrier e.result →+* (A.obj j).carrier e.result)
  (hρ : ∀ {i j} (f : i ⟶ j) z, ρ f z = (states A e.result).map f z)

/-- Value-retaining residual section, using Theorem 1.8(3). -/
noncomputable def residualValue : (states A e.result).sections :=
  ⟨fun i => e.residual (A.obj i) (x i), by
    intro i j f
    let φ : StructureMap (A.obj i) (A.obj j) := A.map f
    exact (e.residual_map φ (ρ f) (hρ f) (x i)).trans
      (congrArg (e.residual (A.obj j)) (hx f))⟩

/-- The residual retains the declared order of the two sides. -/
@[simp]
theorem residualValue_apply (i : U) :
    (residualValue A e x hx ρ hρ).val i = e.residual (A.obj i) (x i) := rfl

/-- An imposed Law cannot distinguish models by its residual at the
selected joint input. Zero is taken in the particular target ring. -/
theorem required_residual_zero (required : ∀ i, e.toLaw.Holds (A.obj i)) (i : U) :
    (residualValue A e x hx ρ hρ).val i = (0 : (A.obj i).carrier e.result) :=
  ((e.holds_iff_jointInputs_and_residual_zero (A.obj i)).mp (required i)).2 (x i)

end Values

/-- Truth readout for a positive formula. For reflection we use the
inverse arrow and transport the actual input back along that arrow. -/
def truthValue [Groupoid.{w} U] (A : U ⥤ Structure σ) {Γ : List σ.SortType}
    (p : Formula σ Γ) (x : ∀ i, Assignment (A.obj i).carrier Γ)
    (hx : ∀ {i j} (f : i ⟶ j), (x i).map
      (show StructureMap _ _ from A.map f).onSort = x j) :
    ((Functor.const U).obj Prop).sections := by
  have forward : ∀ {i j} (_ : i ⟶ j), p.Holds (A.obj i) (x i) → p.Holds (A.obj j) (x j) := by
    intro i j f h
    rw [← hx f]
    exact (show StructureMap _ _ from A.map f).holds_map p (x i) h
  exact ⟨fun i => p.Holds (A.obj i) (x i), fun f =>
    propext ⟨forward f, forward (Groupoid.inv f)⟩⟩

/-- Truth at the chosen tuple is precisely the positive formula reading. -/
@[simp]
theorem truthValue_iff [Groupoid.{w} U] (A : U ⥤ Structure σ) {Γ : List σ.SortType}
    (p : Formula σ Γ) (x : ∀ i, Assignment (A.obj i).carrier Γ) (hx) (i : U) :
    (truthValue A p x hx).val i ↔ p.Holds (A.obj i) (x i) := Iff.rfl

end SHIGURE.Query
