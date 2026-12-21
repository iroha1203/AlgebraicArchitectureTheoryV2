import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor

/-! # Linear maps from the primitive preservation equations (Theorem 22.2a)

## Implementation notes

On local objects a comparison is a finite graph table with two pointwise
checks. Requiring a bijective comparison here would discard the zero map
between nonzero modules. The additive and scalar equations themselves give a
linear map. Its graph gives the reverse Hom correspondence. The category
uses relational composition on the tables, so the functoriality proof also
checks how (22.1) interacts with the linear equations.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.ModuleGraphs.Local

open CategoryTheory FunctionGraph

variable {R : Type u} [CommRing R] {A B C D : Local.{u,v} R}

/-- The two tests on the supplied graph use only entries of the local objects. -/
structure Preserves (A B : Local.{u,v} R) (t : FunctionGraph A.carrier B.carrier) : Prop where
  /-- Each sum is preserved. -/
  add : ∀ x y, value t (Data.add A.table x y) = Data.add B.table (value t x) (value t y)
  /-- Each scalar action is preserved. -/
  smul : ∀ r x, value t (Data.smul A.table r x) = Data.smul B.table r (value t x)

/-- Local arrows are graph tables satisfying the two equations. -/
abbrev Hom (A B : Local.{u,v} R) := {t : FunctionGraph A.carrier B.carrier // Preserves A B t}

/-- A graph comparison is determined pointwise. -/
theorem ext_map {f g : Hom A B} (e : ∀ x, value f.val x = value g.val x) : f = g :=
  Subtype.ext (FunctionGraph.ext e)

/-- The diagonal tests positively for both equations. -/
def identity (A : Local.{u,v} R) : Hom A A :=
  ⟨ofFun id, by
    constructor <;> intros <;> simp only [value_ofFun, id_eq]⟩

/-- Composition is the graph (22.1), including every intermediate vector. -/
def compose (f : Hom A B) (g : Hom B C) : Hom A C :=
  ⟨f.val.comp g.val,
    ⟨fun x y => by simp only [value_comp, f.property.add, g.property.add],
     fun r x => by simp only [value_comp, f.property.smul, g.property.smul]⟩⟩

/-- The diagonal acts as the identity on primitive outputs. -/
theorem identity_apply (x : A.carrier) : value (identity A).val x = x :=
  value_ofFun id x

/-- The middle witness in (22.1) is uniquely determined. -/
theorem compose_apply (f : Hom A B) (g : Hom B C) (x : A.carrier) :
    value (compose f g).val x = value g.val (value f.val x) := value_comp _ _ _

/-- The category of primitive module tables over R. -/
instance : Category.{v} (Local.{u,v} R) where
  Hom := Hom
  id := identity
  comp := compose
  id_comp f := ext_map fun x => by rw [compose_apply, identity_apply]
  comp_id f := ext_map fun x => by rw [compose_apply, identity_apply]
  assoc f g h := ext_map fun x => by simp only [compose_apply]

/-- Equation (22.1) holds on the actual Hom types of this category. -/
theorem comp_graph (f : A ⟶ B) (g : B ⟶ C) (x : A.carrier) (z : C.carrier) :
    (f ≫ g).val.graph () x z ↔ ∃ y, f.val.graph () x y ∧ g.val.graph () y z :=
  MapTable.graph_comp f.val g.val () x z

/-- The two graph equations furnish a linear map with the given point values. -/
def linear (f : A ⟶ B) : A.assemble →ₗ[R] B.assemble where
  toFun := value f.val
  map_add' := f.property.add
  map_smul' := f.property.smul

/-- The graph of any native linear map passes the local preservation tests. -/
def graph (f : A.assemble →ₗ[R] B.assemble) : A ⟶ B :=
  ⟨ofFun f, by
    constructor
    · intro x y
      simp only [value_ofFun]
      exact f.map_add x y
    · intro r x
      simp only [value_ofFun]
      exact f.map_smul r x⟩

/-- Evaluating the graph of a linear map recovers every value. -/
@[simp] theorem linear_graph (f : A.assemble →ₗ[R] B.assemble) :
    linear (graph (A := A) (B := B) f) = f :=
  LinearMap.ext fun x => value_ofFun f x

/-- Evaluate a linear map's graph at a carrier element, removing the graph constructor. -/
theorem graph_apply (f : A.assemble →ₗ[R] B.assemble) (x : A.carrier) :
    value (graph (A := A) (B := B) f).val x = f x :=
  DFunLike.congr_fun (linear_graph (A := A) (B := B) f) x

/-- Reading the assembled comparison recovers all its finite graph entries. -/
@[simp] theorem graph_linear (f : A ⟶ B) : graph (linear f) = f :=
  Subtype.ext (ofFun_value f.val)

/-- Graph entries are exactly the equation for the assembled map. -/
theorem linear_iff (f : A ⟶ B) (x : A.carrier) (y : B.carrier) :
    linear f x = y ↔ f.val.graph () x y := (mem_iff _ _ _).symm

/-- All comparisons of assembled carriers correspond to local comparisons. -/
def homEquiv (A B : Local.{u,v} R) : (A ⟶ B) ≃ (A.assemble →ₗ[R] B.assemble) :=
  ⟨linear, graph, graph_linear, linear_graph⟩

/-- Realize the assembled comparisons in mathlib's module category. -/
def assembly (R : Type u) [CommRing R] : Local.{u,v} R ⥤ ModuleCat.{v} R where
  obj := assemble
  map {A B} f := ModuleCat.ofHom (X := A.assemble) (Y := B.assemble) (linear f)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext identity_apply)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (compose_apply f g))

/-- The inverse on comparisons is given by all finite parts of their actual graphs. -/
def fullyFaithful (R : Type u) [CommRing R] : (assembly.{u,v} R).FullyFaithful where
  preimage {A B} f := graph (A := A) (B := B) f.hom
  map_preimage {A B} f := ModuleCat.hom_ext (linear_graph (A := A) (B := B) f.hom)
  preimage_map f := graph_linear f

/-- The carrier and linear-map case of Theorem 22.2a for arbitrary modules. -/
def categoryIso (R : Type u) [CommRing R] :
    Cat.of (ModuleCat.{v} R) ≅ Cat.of (Local.{u,v} R) :=
  ReadingFunctor.iso (fullyFaithful R) read Data.assemble_read read_assemble

/-- The additive zero comparison is allowed, even with nontrivial kernel. -/
theorem zero_preserves (A B : Local.{u,v} R) :
    Preserves A B (ofFun (fun _ => Data.zero B.table)) :=
  (graph (A := A) (B := B) 0).property

/-- Reading the scalar equation at zero rules out the translated integer graph. -/
theorem translate_fails :
    ¬ Preserves (read (ModuleCat.of ℤ ℤ)) (read (ModuleCat.of ℤ ℤ))
      (ofFun (fun x : ℤ => x + 1)) := by
  intro h
  have e := h.smul (0 : ℤ) (0 : ℤ)
  change value (ofFun (fun x : ℤ => x + 1)) (Data.smul (Data.read (ModuleCat.of ℤ ℤ)) 0 0) =
    Data.smul (Data.read (ModuleCat.of ℤ ℤ)) 0 (value (ofFun (fun x : ℤ => x + 1)) 0) at e
  have z (x : ℤ) : Data.smul (Data.read (ModuleCat.of ℤ ℤ)) (0 : ℤ) x = (0 : ℤ) :=
    (Data.read_smul (ModuleCat.of ℤ ℤ) (0 : ℤ) x).trans (zero_smul ℤ x)
  simp only [value_ofFun, z, zero_add] at e
  exact one_ne_zero e

end SHIGURE.Reconstruction.ModuleGraphs.Local
