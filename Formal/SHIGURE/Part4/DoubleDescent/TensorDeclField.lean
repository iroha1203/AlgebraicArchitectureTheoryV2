import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclChange
import Formal.SHIGURE.Part2.Families.SchemeRealizations

/-!
# Tensor fields in the declaration direction of Setting 10.1

## Implementation notes

Represent a submodule by a quasi-coherent module with a monomorphism.
A morphism only asserts the existence of a factor because this factor
is unique by monicity. A relation is the special case of an operation
with zero target, so the value map adds no data.
-/

noncomputable section
namespace SHIGURE.TensorDecl
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

/-- The same carrier category as in the coefficient comparison. -/
abbrev QC (S : Scheme.{u}) :=
  (show ObjectProperty S.Modules from IsQuasiCoherentModule).FullSubcategory

/-- A quasi-coherent submodule of the input with a linear value on that submodule. -/
structure PartialValue (I O : S.Modules) where
  /-- Actual domain module. -/
  domain : QC S
  /-- Inclusion in the ordered tensor. -/
  incl : domain.obj ⟶ I
  /-- No quotient of the domain is taken. -/
  mono : Mono incl
  /-- Specified value, defined only on the domain. -/
  value : domain.obj ⟶ O

variable (S)

/-- Ordered tensors of retained quasi-coherent modules, including empty inputs. -/
def inputs (Γ : List (SortName U)) : (SortName U → QC S) ⥤ S.Modules where
  obj A := tensorModules (fun i => (A i).obj) Γ
  map m := tensorModulesMap (fun i => (m i).hom) Γ
  map_id A := tensorModulesMap_id (fun i => (A i).obj) Γ
  map_comp f g := tensorModulesMap_comp (fun i => (f i).hom) (fun i => (g i).hom) Γ

/-- Underlying sheaf of modules at a retained sort. -/
def output (s : SortName U) : (SortName U → QC S) ⥤ S.Modules where
  obj A := (A s).obj
  map m := (m s).hom

variable (d : Declaration P)

/-- A total operation is a small hom. Store it in the same universe as
the domain module of a partial operation without changing preservation. -/
def raise (a : DeclFields.Field.{u,u+1,u,u} (QC S) d) :
    DeclFields.Field.{u,u+1,u,u+1} (QC S) d where
  Value X := ULift.{u+1} (a.Value X)
  Pres x y m := a.Pres x.down y.down m
  identity x := a.identity x.down
  compose := a.compose

/-- Transport acts on the underlying morphism. -/
def raiseChange {a : DeclFields.Field.{u,u+1,u,u} (QC S) d} (b : Change a) :
    Change (raise S d a) where
  move e x := ⟨b.move e x.down⟩
  forward e x := b.forward e x.down
  backward e x := b.backward e x.down

/-- Total operations and quantities are morphisms out of an ordered tensor. -/
def total (a : Arity (SortName (scope d))) :=
  raise S d (arrowField d (inputs S a.inputs) (output S a.output))

/-- The two preservation diagrams have to use exactly the same factor. -/
def guarded (F G : (SortName (scope d) → QC S) ⥤ S.Modules) :
    DeclFields.Field.{u,u+1,u,u+1} (QC S) d where
  Value X := PartialValue (F.obj (slots X)) (G.obj (slots X))
  Pres a b m := ∃ k : a.domain.obj ⟶ b.domain.obj,
    a.incl ≫ F.map (slotsMap m) = k ≫ b.incl ∧
    a.value ≫ G.map (slotsMap m) = k ≫ b.value
  identity {X} a := by
    refine ⟨𝟙 _, ?_, ?_⟩
    · change a.incl ≫ F.map (𝟙 (slots X)) = _
      simp
    · change a.value ≫ G.map (𝟙 (slots X)) = _
      simp
  compose {X Y Z a b c f g} h k := by
    obtain ⟨m, hm, hm'⟩ := h
    obtain ⟨n, hn, hn'⟩ := k
    refine ⟨m ≫ n, ?_, ?_⟩
    · change a.incl ≫ F.map (slotsMap f ≫ slotsMap g) = _
      rw [F.map_comp, ← Category.assoc, hm, Category.assoc, hn, Category.assoc]
    · change a.value ≫ G.map (slotsMap f ≫ slotsMap g) = _
      rw [G.map_comp, ← Category.assoc, hm', Category.assoc, hn', Category.assoc]

/-- A partial operation in the closure of the named symbol. -/
def partialOp (a : Arity (SortName (scope d))) :=
  guarded S d (inputs S a.inputs) (output S a.output)

/-- A relation has no output constraint because the map to zero is unique. -/
def relation (Γ : List (SortName (scope d))) :=
  guarded S d (inputs S Γ) ((CategoryTheory.Functor.const _).obj 0)

end SHIGURE.TensorDecl
