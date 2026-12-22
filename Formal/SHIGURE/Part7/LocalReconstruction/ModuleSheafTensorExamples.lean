import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafOperations
import Mathlib.AlgebraicGeometry.Properties

/-! # A compatible and an incompatible binary operation on the same carrier

## Implementation notes

The structure sheaf has its ordinary multiplication, obtained by applying
the tensor left unit twice. The second proposed family agrees with it on
the whole scheme and vanishes on every proper open. Every individual graph
is bilinear. On the spectrum of a product of nonzero rings, the restriction
of the pair of unit sections distinguishes these two families.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.Binary

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TensorRealization
open RealizationFamilies FunctionGraph

/-- A repeated input sort with two distinct positions. -/
def arity : Arity PUnit.{u+1} := ⟨[.unit, .unit], .unit⟩

/-- The actual structure module on an arbitrary scheme. -/
def carrier (X : Scheme.{u}) : PUnit.{u+1} → X.Modules := fun _ => unitModule X

/-- Multiplication from the ordered tensor product including its terminal unit. -/
def product (X : Scheme.{u}) :
    tensorModules (carrier X) arity.inputs ⟶ carrier X arity.output :=
  (tensorModuleLeftUnit (tensorModule (unitModule X) (unitModule X))).hom ≫
    (tensorModuleLeftUnit (unitModule X)).hom

/-- One section of the structure sheaf for each argument. -/
def ones (X : Scheme.{u}) (U : X.Opens) :
    ∀ i : TensorPosition arity.inputs, (carrier X i.1).val.obj (op U) :=
  fun _ => (1 : Γ(X, U))

/-- The positive family evaluates to the unit at the pair of units. -/
theorem at_units (X : Scheme.{u}) (U : X.Opens) :
    value (((readOperation (carrier X) arity (product X)).val U).val) (ones X U) =
      (1 : Γ(X, U)) := by
  rw [readOperation_apply]
  let M := unitModule X
  let e := (1 : Γ(X, U))
  let z := tensorModulePure M M (op U) e e
  have a := (tensorModuleLeftUnit_pure (tensorModule M M) (op U) e z).trans
    (one_smul Γ(X, U) z)
  have b := (tensorModuleLeftUnit_pure M (op U) e e).trans (one_smul Γ(X, U) e)
  change (product X).val.app (op U)
    (pureTensorSections (carrier X) U [.unit, .unit] (ones X U)) = _
  rw [pureTensorSections_cons, pureTensorSections_cons, pureTensorSections_nil]
  exact (congrArg (fun y => (tensorModuleLeftUnit M).hom.val.app (op U) y) a).trans b

/-- Each open still has a bilinear graph if every proper open is assigned
the zero map. -/
def changed (X : Scheme.{u}) : SectionGraphs (carrier X) arity := by
  classical
  exact fun U => if U = ⊤ then (readOperation (carrier X) arity (product X)).val U
    else (readOperation (carrier X) arity 0).val U

/-- Naturality fails on any proper nonempty open. -/
theorem not_compatible (X : Scheme.{u}) (U : X.Opens) [Nonempty U] (hu : U ≠ ⊤) :
    ¬ Compatible (changed X) := by
  intro h
  have e := h (show U ≤ ⊤ from le_top) (ones X ⊤)
  have c : changed X U = (readOperation (carrier X) arity 0).val U := if_neg hu
  have d : changed X ⊤ = (readOperation (carrier X) arity (product X)).val ⊤ := if_pos rfl
  rw [c, d, at_units, readOperation_apply] at e
  have one := (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.map_one
  exact one_ne_zero (one.symm.trans (show (X.presheaf.map
    (homOfLE (show U ≤ ⊤ from le_top)).op) (1 : Γ(X, ⊤)) = (0 : Γ(X, U)) from e))

/-- On the same scheme, multiplication passes the test and changing just
the proper opens fails it. -/
theorem product_test (R : Type u) [CommRing R] [Nontrivial R] :
    let X := Spec (CommRingCat.of (R × R))
    Compatible (readOperation (carrier X) arity (product X)).val ∧
      ¬ Compatible (changed X) := by
  intro X
  let U : X.Opens := PrimeSpectrum.basicOpen ((1, 0) : R × R)
  obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  let x := PrimeSpectrum.comap (RingHom.fst R R) z
  let y := PrimeSpectrum.comap (RingHom.snd R R) z
  have hx : x ∈ U := by
    change (1 : R) ∉ z.asIdeal
    exact fun h => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hy : y ∉ U := by
    change ¬ ((0 : R) ∉ z.asIdeal)
    exact fun h => h (Ideal.zero_mem _)
  haveI : Nonempty U := ⟨⟨x, hx⟩⟩
  have proper : U ≠ ⊤ := fun h => hy (h.symm ▸ (show y ∈ (⊤ : X.Opens) from trivial))
  exact ⟨(readOperation _ _ _).property, not_compatible X U proper⟩

/-- Assembly returns multiplication itself. No morphism from the same
tensor sheaf realizes the incompatible collection on all opens. -/
theorem reconstruction_test (R : Type u) [CommRing R] [Nontrivial R] :
    let X := Spec (CommRingCat.of (R × R))
    assembleOperation (E := carrier X) (fun _ => unitModule_isQuasiCoherent X)
        (readOperation (carrier X) arity (product X)) = product X ∧
      ¬ ∃ g : tensorModules (carrier X) arity.inputs ⟶ carrier X arity.output,
        ∀ U x, g.val.app (op U) (pureTensorSections (carrier X) U arity.inputs x) =
          value (changed X U).val x := by
  intro X
  refine ⟨(operationEquiv (E := carrier X) (fun _ => unitModule_isQuasiCoherent X)
    arity).apply_symm_apply (product X), ?_⟩
  rintro ⟨g, hg⟩
  have e : (readOperation (carrier X) arity g).val = changed X := funext fun U =>
    Subtype.ext (FunctionGraph.ext fun x =>
      (readOperation_apply (carrier X) arity g U x).trans (hg U x))
  apply (product_test R).2
  exact e ▸ (readOperation (carrier X) arity g).property

/-- For the empty input context the identity of the structure module
recovers its distinguished unit on every open. -/
theorem nullary_test (X : Scheme.{u}) (U : X.Opens) :
    let a : Arity PUnit.{u+1} := ⟨[], .unit⟩
    let g : tensorModules (carrier X) a.inputs ⟶ carrier X a.output := 𝟙 (unitModule X)
    let d := readOperation (carrier X) a g
    assembleOperation (E := carrier X) (fun _ => unitModule_isQuasiCoherent X) d = g ∧
      ∀ x, value (d.val U).val x = (1 : Γ(X, U)) := by
  intro a g d
  refine ⟨(operationEquiv (E := carrier X) (fun _ => unitModule_isQuasiCoherent X)
    a).apply_symm_apply g, ?_⟩
  exact fun x => (readOperation_apply (carrier X) a g U x).trans
    (pureTensorSections_nil (carrier X) U x)

end SHIGURE.Reconstruction.ModuleSheaf.Binary
