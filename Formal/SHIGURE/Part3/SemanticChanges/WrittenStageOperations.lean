import Formal.SHIGURE.Part3.SemanticChanges.OriginalPredicateDescent

/-!
# Structural operations for reading written programs

The argument values, bound environment and primitive graph are separate steps of
Construction 7.5. Their graphs use arbitrary parameter objects. Positive formulas
use the order of subobjects, so existential images and disjunctions can hold locally.
-/

open CategoryTheory

universe u v w t h d

namespace SHIGURE.SemanticChanges.WrittenStage

open ProgramTerm ActualPrimitivePredicate

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O)

/-- The actual input representing a profile in the chosen model. -/
abbrev Input (Γ : List S.SortType) := (r.input Γ).obj (r.carrier B)

/-- The actual carrier at an occurrence of a sort. -/
abbrev Carrier (s : S.SortType) := r.view.obj (r.carrier B s)

/-- One application invokes the primitive bearing the original symbol's name. -/
def primitive : (op : Operation S) → StageValue (Input r B op.arity.inputs) (Carrier r B op.arity.output)
  | .total f => StageValue.ofTotal (r.total B f)
  | .quantity q => StageValue.ofTotal (r.quantity B q)
  | .partialOp p => StageValue.ofAmbient ⟨r.domain B p, r.partialValue B p⟩

/-- The graph of a named application uses its entire displayed domain. -/
theorem primitive_holds_iff (op : Operation S) {Z : r.Ambient}
    (x : Z ⟶ Input r B op.arity.inputs) (y : Z ⟶ Carrier r B op.arity.output) :
    (primitive r B op).holds x y ↔ operation B op x y := by cases op <;> rfl

variable {D : Type*} [Category* D] {X Y V E Z : D}

/-- Assemble a representable tuple from its actual coordinates. The coordinates need
only separate arrows into this operand profile. -/
def tuple {I : Type*} {A : I → D} (p : (i : I) → StageValue X (A i))
    (π : (i : I) → Y ⟶ A i)
    (ext : ∀ {U : D} {a b : U ⟶ Y}, (∀ i, a ≫ π i = b ≫ π i) → a = b) : StageValue X Y where
  holds x y := ∀ i, (p i).holds x (y ≫ π i)
  restrict h k i := by simpa only [Category.assoc] using (p i).restrict (h i) k
  functional h h' := ext (fun i => (p i).functional (h i) (h' i))

/-- Evaluate the initializer first and retain the old environment in the extension.
Joint monicity is required only of this pair of binding coordinates. -/
def strictBind (init : StageValue X V) (body : StageValue E Y)
    (head : E ⟶ V) (tail : E ⟶ X)
    (ext : ∀ {U : D} {a b : U ⟶ E}, a ≫ head = b ≫ head → a ≫ tail = b ≫ tail → a = b) :
    StageValue X Y where
  holds x y := ∃ e, init.holds x (e ≫ head) ∧ e ≫ tail = x ∧ body.holds e y
  restrict h k := by
    obtain ⟨e, hi, ht, hb⟩ := h
    exact ⟨k ≫ e, by simpa only [Category.assoc] using init.restrict hi k,
      by rw [Category.assoc, ht], body.restrict hb k⟩
  functional h h' := by
    obtain ⟨e, hi, ht, hb⟩ := h
    obtain ⟨e', hi', ht', hb'⟩ := h'
    obtain rfl := ext (init.functional hi hi') (ht.trans ht'.symm)
    exact body.functional hb hb'

/-- A successful strict binding entails a successful initializer even when its body
has no occurrence of the new variable. -/
theorem strictBind_domain_le (init : StageValue X V) (body : StageValue E Y)
    (head : E ⟶ V) (tail : E ⟶ X)
    (ext : ∀ {U : D} {a b : U ⟶ E}, a ≫ head = b ≫ head → a ≫ tail = b ≫ tail → a = b) :
    (strictBind init body head tail ext).domain ≤ init.domain := by
  rintro _ _ ⟨_, e, hi, _, _⟩
  exact ⟨e ≫ head, hi⟩

/-- Generalized inputs belonging to every subobject containing the given sieve.
This computes a least subobject whenever the resulting sieve is representable. -/
def subobjectHull (p : Sieve X) : Sieve X where
  arrows _ x := ∀ m : MonoOver X, p ≤ StageValue.monoSieve m → Factors x m
  downward_closed h k m hm := (StageValue.monoSieve m).downward_closed (h m hm) k

/-- Testing against a subobject computes precisely the universal property of the hull. -/
theorem subobjectHull_le_iff (p : Sieve X) (m : MonoOver X) :
    subobjectHull p ≤ StageValue.monoSieve m ↔ p ≤ StageValue.monoSieve m := by
  constructor
  · intro h Z x hx
    exact h _ (fun n hn => hn _ hx)
  · intro h Z x hx
    exact hx m h

/-- Equality on the indicated two positions is stable on every parameter object. -/
def equalizerSieve (f g : X ⟶ Y) : Sieve X where
  arrows _ x := x ≫ f = x ≫ g
  downward_closed h k := by simp only [Category.assoc, h]

/-- In a graph atom the operation's input and output are read at their original positions. -/
def graphSieve (p : StageValue Y V) (args : X ⟶ Y) (out : X ⟶ V) : Sieve X where
  arrows _ x := p.holds (x ≫ args) (x ≫ out)
  downward_closed h k := by simpa only [Category.assoc] using p.restrict h k

end SHIGURE.SemanticChanges.WrittenStage
