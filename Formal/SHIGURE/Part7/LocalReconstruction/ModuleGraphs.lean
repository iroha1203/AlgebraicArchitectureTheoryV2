import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.MinimalAxioms

/-! # Reading an arbitrary module from its primitive graphs (Theorem 22.2a, mode 1)

## Implementation notes

Zero, addition and the scalar action are tags in a single input type. Thus a
single finite table can query all three at once, including negative answers to
graph queries. The additive inverse is computed by the scalar −1. The axioms
below refer only to outputs of the tables and the coefficient ring. In
particular they do not quantify over modules or chosen bases. The comparison
uses `ModuleCat` directly so its result is a carrier of the tensor operations
of Chapter 4. The extensionality lemmas for additive groups and modules
remove any implementation choices in natural and integer multiplication.
-/

noncomputable section

universe u v w

namespace SHIGURE.Reconstruction

/-- A map table for one domain and one codomain. -/
abbrev FunctionGraph (X : Type u) (Y : Type v) :=
  MapTable (fun _ : Unit => X) (fun _ => Y)

namespace FunctionGraph

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Store the graph of a single map on every finite set of pairs. -/
def ofFun (f : X → Y) : FunctionGraph X Y := MapTable.read fun _ => f

/-- The unique output at each input, determined by the singleton queries. -/
def value (a : FunctionGraph X Y) : X → Y := a.apply ()

/-- The graph query tests the value of the recovered map. -/
theorem mem_iff (a : FunctionGraph X Y) (x : X) (y : Y) :
    a.graph () x y ↔ value a x = y := a.graph_iff () x y

/-- Normalize evaluation after reading a function to its value on the specified input. -/
@[simp] theorem value_ofFun (f : X → Y) (x : X) : value (ofFun f) x = f x :=
  MapTable.apply_read _ _ _

/-- Two tables agree at every slot if their unique output functions agree. -/
theorem ext {a b : FunctionGraph X Y} (h : ∀ x, value a x = value b x) : a = b :=
  MapTable.ext fun _ x => h x

/-- Normalize reading after evaluation to the original finite data. -/
@[simp] theorem ofFun_value (a : FunctionGraph X Y) : ofFun (value a) = a :=
  ext (value_ofFun _)

/-- The total graph correspondence, independently of the size of either type. -/
def equiv (X : Type u) (Y : Type v) : (X → Y) ≃ FunctionGraph X Y :=
  ⟨ofFun, value, fun f => funext (value_ofFun f), ofFun_value⟩

/-- Equation (22.1) computes ordinary function composition. -/
theorem value_comp (a : FunctionGraph X Y) (b : FunctionGraph Y Z) (x : X) :
    value (a.comp b) x = value b (value a x) := by
  rw [← mem_iff, MapTable.graph_comp]
  exact ⟨value a x, (mem_iff _ _ _).mpr rfl, (mem_iff _ _ _).mpr rfl⟩

end FunctionGraph

namespace ModuleGraphs

/-- The nullary, binary and scalar-indexed unary inputs of Theorem 22.2a. -/
inductive Input (R : Type u) (X : Type v)
  /-- Query the zero vector. -/
  | zero
  /-- Query a sum. -/
  | add (x y : X)
  /-- Query multiplication by the coefficient r. -/
  | smul (r : R) (x : X)

/-- All the primitive graphs, with totality and uniqueness but no linearity yet. -/
abbrev Data (R : Type u) (X : Type v) := FunctionGraph (Input R X) X

variable {R : Type u} {X : Type v}

namespace Data

/-- The zero specified by the graph. -/
def zero (d : Data R X) : X := FunctionGraph.value d .zero

/-- The addition specified by the graph. -/
def add (d : Data R X) (x y : X) : X := FunctionGraph.value d (.add x y)

/-- The scalar action specified by the graph. -/
def smul (d : Data R X) (r : R) (x : X) : X := FunctionGraph.value d (.smul r x)

/-- Equality of the three operations determines every finite part of the table. -/
theorem ext {d e : Data R X} (h₀ : zero d = zero e)
    (hadd : ∀ x y, add d x y = add e x y) (hₛ : ∀ r x, smul d r x = smul e r x) :
    d = e := by
  apply FunctionGraph.ext
  intro i
  cases i with
  | zero => exact h₀
  | add x y => exact hadd x y
  | smul r x => exact hₛ r x

variable [CommRing R]

/-- Module equations tested solely on the three recovered graph outputs. -/
structure Valid (d : Data R X) : Prop where
  /-- Associativity. -/
  assoc : ∀ x y z, add d (add d x y) z = add d x (add d y z)
  /-- Commutativity. -/
  comm : ∀ x y, add d x y = add d y x
  /-- Left unit. -/
  left : ∀ x, add d (zero d) x = x
  /-- The scalar unit acts as the identity. -/
  unit : ∀ x, smul d 1 x = x
  /-- Compatibility with composition of scalars. -/
  mul : ∀ r s x, smul d (r * s) x = smul d r (smul d s x)
  /-- Distribution over vector sums. -/
  sum : ∀ r x y, smul d r (add d x y) = add d (smul d r x) (smul d r y)
  /-- Distribution over scalar sums. -/
  scalarSum : ∀ r s x, smul d (r + s) x = add d (smul d r x) (smul d s x)
  /-- The zero scalar acts by the specified zero. -/
  scalarZero : ∀ x, smul d 0 x = zero d
  /-- Every scalar preserves the specified zero. -/
  onZero : ∀ r, smul d r (zero d) = zero d

namespace Valid

variable {d : Data R X}

/-- The negative of each element is forced by the table, even in the zero ring. -/
theorem neg (h : Valid d) (x : X) : add d (smul d (-1) x) x = zero d := by
  have e := h.scalarSum (-1) 1 x
  rw [neg_add_cancel, h.scalarZero, h.unit] at e
  exact e.symm

/-- Construct the additive group without reading an extra inverse table. -/
def group (h : Valid d) : AddCommGroup X :=
  letI : Add X := ⟨add d⟩
  letI : Zero X := ⟨zero d⟩
  letI : Neg X := ⟨smul d (-1)⟩
  { AddGroup.ofLeftAxioms h.assoc h.left h.neg with add_comm := h.comm }

/-- Construct the scalar action on the recovered additive group. -/
def module (h : Valid d) : letI := h.group
    Module R X :=
  letI := h.group
  { smul := smul d
    one_smul := h.unit
    mul_smul := h.mul
    smul_add := h.sum
    add_smul := h.scalarSum
    zero_smul := h.scalarZero
    smul_zero := h.onZero }

/-- The result has exactly the underlying type whose elements were queried. -/
def assemble (h : Valid d) : ModuleCat.{v} R :=
  letI := h.group
  letI := h.module
  ModuleCat.of R X

end Valid

/-- Evaluate the three native operations for a single primitive question. -/
def eval (M : ModuleCat.{v} R) : Input R M → M
  | .zero => 0
  | .add x y => x + y
  | .smul r x => r • x

/-- The tables of an arbitrary module, including all its nullary data. -/
def read (M : ModuleCat.{v} R) : Data R M := FunctionGraph.ofFun (eval M)

/-- Normalize the zero of a read table to the original module zero. -/
@[simp] theorem read_zero (M : ModuleCat.{v} R) : zero (read M) = 0 :=
  FunctionGraph.value_ofFun (eval M) .zero

/-- Normalize table addition to addition in the original module. -/
@[simp] theorem read_add (M : ModuleCat.{v} R) (x y : M) : add (read M) x y = x + y :=
  FunctionGraph.value_ofFun (eval M) (.add x y)

/-- Normalize table scaling to scalar multiplication in the original module. -/
@[simp] theorem read_smul (M : ModuleCat.{v} R) (r : R) (x : M) : smul (read M) r x = r • x :=
  FunctionGraph.value_ofFun (eval M) (.smul r x)

/-- Every module passes all the primitive checks. -/
theorem valid_read (M : ModuleCat.{v} R) : Valid (read M) where
  assoc x y z := by simp only [read_add, add_assoc]
  comm x y := by simp only [read_add, add_comm]
  left x := by simp only [read_add, read_zero, zero_add]
  unit x := by simp only [read_smul, one_smul]
  mul r s x := by simp only [read_smul, mul_smul]
  sum r x y := by simp only [read_smul, read_add, smul_add]
  scalarSum r s x := by simp only [read_smul, read_add, add_smul]
  scalarZero x := by simp only [read_smul, read_zero, zero_smul]
  onZero r := by simp only [read_smul, read_zero, smul_zero]

/-- The standard integer module passes the equations on the same carrier
as the rejected graph below. -/
theorem integer_valid : Valid (read (ModuleCat.of ℤ ℤ)) := valid_read _

/-- A total single-valued table can still fail the unit equation on the native
integer carrier: all scalar actions in this table output zero. -/
def zeroAction : Data ℤ ℤ := FunctionGraph.ofFun fun
  | .zero => 0
  | .add x y => x + y
  | .smul _ _ => 0

/-- On the same set as the integer module, zero scalar action for every
coefficient violates the scalar unit law. -/
theorem zeroAction_invalid : ¬ Valid zeroAction := by
  intro h
  have e := h.unit 1
  simp only [smul, zeroAction, FunctionGraph.value_ofFun] at e
  exact zero_ne_one e

/-- The original graphs, including all values at arbitrary scalars, are recovered. -/
theorem read_assemble {d : Data R X} (h : Valid d) : read h.assemble = d :=
  ext (read_zero h.assemble) (read_add h.assemble) (read_smul h.assemble)

/-- On a fixed set, addition and scalar action determine the bundled module. -/
theorem of_eq {X : Type v} (a b : AddCommGroup X)
    (P : letI := a; Module R X) (Q : letI := b; Module R X)
    (ha : (letI := a; HAdd.hAdd : X → X → X) = (letI := b; HAdd.hAdd : X → X → X))
    (hs : ∀ (r : R) (x : X), (letI := a; letI := P; r • x) =
      (letI := b; letI := Q; r • x)) :
    (letI := a; letI := P; ModuleCat.of R X) = (letI := b; letI := Q; ModuleCat.of R X) := by
  have h : a = b := AddCommGroup.ext ha
  subst b
  letI := a
  have eq := Module.ext' P Q hs
  subst Q
  rfl

/-- Assembly recovers the entire native module, with its original type. -/
theorem assemble_read (M : ModuleCat.{v} R) : (valid_read M).assemble = M :=
  of_eq (R := R) (valid_read M).group M.isAddCommGroup (valid_read M).module M.isModule
    (funext fun x => funext (read_add M x)) (read_smul M)

end Data

/-- The local module category has objects given by a carrier, tables and equations. -/
structure Local (R : Type u) [CommRing R] where
  /-- The carrier is retained before linear structure is assembled. -/
  carrier : Type v
  /-- All finite tables of the three operations. -/
  table : Data R carrier
  /-- Satisfaction of the primitive equations at every input. -/
  valid : Data.Valid table

namespace Local

variable [CommRing R]

/-- Read an arbitrary module on its own carrier. -/
def read (M : ModuleCat.{v} R) : Local R := ⟨M, Data.read M, Data.valid_read M⟩

/-- The carrier reconstructed by the scalar and additive equations. -/
def assemble (A : Local.{u,v} R) : ModuleCat.{v} R := A.valid.assemble

/-- Reading after assembly returns all finite graph queries unchanged. -/
theorem read_assemble (A : Local.{u,v} R) : read A.assemble = A := by
  obtain ⟨X, t, h⟩ := A
  exact congrArg (fun s : {d : Data R X // Data.Valid d} =>
    Local.mk X s.val s.property) (Subtype.ext (Data.read_assemble h) :
      (⟨Data.read h.assemble, Data.valid_read h.assemble⟩ : {d : Data R X // Data.Valid d}) =
        ⟨t, h⟩)

/-- The object correspondence does not require a finite generating set. -/
def equiv (R : Type u) [CommRing R] : ModuleCat.{v} R ≃ Local.{u,v} R :=
  ⟨read, assemble, Data.assemble_read, read_assemble⟩

/-- Local objects with the same assembled module agree even at nonsingleton tables. -/
theorem ext {A B : Local.{u,v} R} (h : A.assemble = B.assemble) : A = B :=
  (equiv R).symm.injective h

/-- The assembled sum is computed at the addition tag. -/
theorem add (A : Local.{u,v} R) (x y : A.assemble) :
    x + y = Data.add A.table x y := rfl

/-- The assembled scalar action is computed at the corresponding scalar tag. -/
theorem smul (A : Local.{u,v} R) (r : R) (x : A.assemble) :
    r • x = Data.smul A.table r x := rfl

end Local

end SHIGURE.Reconstruction.ModuleGraphs
