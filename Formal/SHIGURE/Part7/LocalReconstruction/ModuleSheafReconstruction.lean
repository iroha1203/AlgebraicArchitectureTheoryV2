import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafMaps
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafSections

/-! # Recovery of module sheaves and all linear comparisons (Theorem 22.2a)

## Implementation notes

The additive and scalar tests on each individual open give its linear
map. The remaining output equation is precisely naturality for the
restriction maps. Uniqueness on all sections gives full faithfulness.
The strict object equalities then allow ReadingFunctor to take the
prescribed section tables on objects, with no selection of representatives.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite FunctionGraph ModuleGraphs

variable {X : Scheme.{u}} {A B C : Table X}

/-- The linear map on each open commutes with restrictions, hence gives a
linear morphism between the assembled sheaves. -/
def assembleMap (f : A ⟶ B) : assemble A ⟶ assemble B :=
  ⟨{ app := fun U => (Local.assembly Γ(X, U.unop)).map (component f U.unop)
     naturality := fun i =>
       ModuleCat.hom_ext (LinearMap.ext (f.property.natural i.unop)) }⟩

/-- The raw outputs of a comparison have the same graph as the assembled map. -/
theorem assembleMap_iff (f : A ⟶ B) (U : X.Opens) (x : A.carrier U) (y : B.carrier U) :
    (assembleMap f).app U x = y ↔ (f.val U).graph () x y := (mem_iff _ _ _).symm

/-- Record all finite pieces of the graphs of a linear sheaf map. -/
def graph (g : assemble A ⟶ assemble B) : A ⟶ B :=
  ⟨fun U => ofFun (g.app U),
    ⟨fun U => (Local.graph (A := A.localData U) (B := B.localData U)
      (g.val.app (op U)).hom).property,
      by
        intro U V i x
        simp only [value_ofFun]
        exact PresheafOfModules.naturality_apply g.val i.op x⟩⟩

/-- A comparison of section tables comes from exactly one sheaf map
precisely when it passes the primitive tests. -/
theorem preserves_iff (f : Outputs A B) :
    Preserves f ↔ ∃! g : assemble A ⟶ assemble B,
      ∀ (U : X.Opens) (x : A.carrier U), g.app U x = value (f U) x := by
  constructor
  · intro h
    refine ⟨assembleMap (A := A) (B := B) ⟨f, h⟩, fun _ _ => rfl, ?_⟩
    intro g hg
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    exact hg U x
  · rintro ⟨g, hg, _⟩
    have same : (graph g).val = f :=
      funext fun U => FunctionGraph.ext fun x => (value_ofFun (g.app U) x).trans (hg U x)
    exact same ▸ (graph g).property

/-- Assembly respects the actual diagonal and relational composition. -/
def assembly (X : Scheme.{u}) : Table X ⥤ X.Modules where
  obj := assemble
  map := assembleMap
  map_id A := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    exact identity_apply (A := A) U x
  map_comp f g := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    exact compose_apply f g U x

/-- The inverse on comparisons is obtained by testing the given section maps. -/
def fullyFaithful (X : Scheme.{u}) : (assembly X).FullyFaithful where
  preimage := graph
  map_preimage f := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    exact value_ofFun (f.app U) x
  preimage_map f := Subtype.ext (funext fun U => ofFun_value (f.val U))

/-- Read a sheaf and all its comparisons into finite tables. -/
def reading (X : Scheme.{u}) : X.Modules ⥤ Table X :=
  ReadingFunctor.reading (fullyFaithful X) read assemble_read

/-- Theorem 22.2a for the module carriers on an arbitrary scheme. -/
def categoryIso (X : Scheme.{u}) : Cat.of X.Modules ≅ Cat.of (Table X) :=
  ReadingFunctor.iso (fullyFaithful X) read assemble_read read_assemble

/-- Reading followed by assembly returns every object and every morphism. -/
theorem reading_assembly (X : Scheme.{u}) : reading X ⋙ assembly X = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (categoryIso X).hom_inv_id

/-- The table functor also returns all comparisons in the other direction. -/
theorem assembly_reading (X : Scheme.{u}) : assembly X ⋙ reading X = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (categoryIso X).inv_hom_id

/-- Transport of a sheaf section along an equality of its two sheaves. -/
theorem cast_apply {M N : X.Modules} (h : M = N) (U : X.Opens)
    (x : Γ(M, U)) (y : Γ(N, U)) (e : HEq x y) :
    (eqToHom h).app U x = y := by
  subst N
  exact eq_of_heq e

/-- Despite the transport of the two reconstructed endpoints, every open
sees the original map on its sections. -/
theorem reading_map_apply {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    value (((reading X).map f).val U) x = f.app U x := by
  have e := congrArg (fun g : assemble (read M) ⟶ assemble (read N) => g.app U x)
    (ReadingFunctor.map (fullyFaithful X) read assemble_read f)
  have h : (eqToHom (assemble_read M)).app U x = x := cast_apply _ _ _ _ HEq.rfl
  have k : (eqToHom (assemble_read N).symm).app U (f.app U x) = f.app U x :=
    cast_apply _ _ _ _ HEq.rfl
  exact e.trans ((congrArg
    (fun z : Γ(M, U) => (eqToHom (assemble_read N).symm).app U (f.app U z)) h).trans k)

/-- Evaluation in the category of modules over a single ring of sections. -/
def sectionFunctor (U : X.Opens) : X.Modules ⥤ ModuleCat.{u} Γ(X, U) where
  obj M := sections M U
  map f := f.val.app (op U)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation of the reconstructed object and of every comparison agrees
with the original mode 1 reconstruction on that open set. -/
theorem evaluation_assembly (U : X.Opens) :
    assembly X ⋙ sectionFunctor U = evaluate U ⋙ Local.assembly Γ(X, U) := rfl

end SHIGURE.Reconstruction.ModuleSheaf
