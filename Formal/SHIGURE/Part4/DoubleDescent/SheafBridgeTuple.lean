import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeNames

/-! # Retyping a tuple of sheaf sections is a natural isomorphism

## Implementation notes

Use the actual map of Chapter 4 on sections, with inverse given by reading
each original variable position. This avoids comparing arbitrary choices of
finite products and works for a noninjective map of sorts as well.
-/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}
variable {K L : Type u} (g : K → L) (A : L → ZariskiSheaf B)

/-- The inverse reads the same variable in the renamed tuple. -/
def tupleIso (Γ : List K) : sheafTuple (A ∘ g) Γ ≅ sheafTuple A (Γ.map g) where
  hom := renameTuple g A Γ
  inv := ⟨{ app := fun T => ↾fun x =>
              let a : Assignment (fun s => (A s).val.obj T) (Γ.map g) := x
              (⟨fun i => a.get (i.mapSorts g)⟩ : Assignment (fun k => (A (g k)).val.obj T) Γ)
            naturality := by intros; rfl }⟩
  hom_inv_id := by
    ext T x
    apply Assignment.ext
    intro s i
    exact Assignment.mapSorts_apply (X := fun l => (A l).val.obj T) g x i
  inv_hom_id := by
    ext T x
    apply Assignment.ext_mapSorts g
    intro s i
    let a : Assignment (fun s => (A s).val.obj T) (Γ.map g) := x
    let pre : Assignment (fun k => (A (g k)).val.obj T) Γ := ⟨fun j => a.get (j.mapSorts g)⟩
    exact Assignment.mapSorts_apply (X := fun l => (A l).val.obj T) g pre i

/-- Retyping to a named target profile. -/
def atInputs {Γ : List K} {Δ : List L} (e : Γ.map g = Δ) :
    sheafTuple (A ∘ g) Γ ≅ sheafTuple A Δ := by
  subst Δ
  exact tupleIso g A Γ

/-- Arbitrary maps of sheaves commute with the same positional retyping. -/
theorem natural {A C : L → ZariskiSheaf B} (m : ∀ s, A s ⟶ C s)
    {Γ : List K} {Δ : List L} (e : Γ.map g = Δ) :
    (atInputs g A e).hom ≫ sheafTupleMap m Δ =
      sheafTupleMap (fun k => m (g k)) Γ ≫ (atInputs g C e).hom := by
  subst Δ
  ext T x
  apply Assignment.ext_mapSorts g
  intro s i
  let a : Assignment (fun k => (A (g k)).val.obj T) Γ := x
  let f := fun s => ⇑((m s).val.app T)
  change f _ ((a.mapSorts (X := fun l => (A l).val.obj T) g).get (i.mapSorts g)) =
    ((a.map (fun s => f (g s))).mapSorts (X := fun l => (C l).val.obj T) g).get (i.mapSorts g)
  rw [Assignment.mapSorts_apply, Assignment.mapSorts_apply]
  rfl

end SHIGURE.SheafBridge
