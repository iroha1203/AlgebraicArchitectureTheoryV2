import Formal.SHIGURE.Part7.LocalReconstruction.SheafStructures
import Formal.SHIGURE.Part2.Realizations.SheafStructureMaps

/-! # Recovering all primitive sheaf morphisms (Theorem 22.2a)

## Implementation notes

A local arrow consists of natural graphs of sections at each sort. The
preservation equations below are imposed separately at every test object.
Relation and domain entries are preserved in the forward direction. No
restriction on how a graph acts on a splitting cover is imposed.

We use the Hom bijection to verify closure under identities and composition.
Their actual tables are the equality graph and the relational composites.
-/

namespace SHIGURE.Reconstruction.SheafTables.Diagram

open CategoryTheory Opposite

universe u v w

noncomputable section

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {σ : Signature.{u}}
variable {A B D : Diagram σ J}

/-- A family of natural graphs on the specified carrier sections. -/
abbrev Family (A B : Diagram σ J) := ∀ s, SheafGraph (A.carrier s) (B.carrier s)

/-- Unique graph outputs define a family of natural transformations. -/
def components (d : Family A B) (s : σ.SortType) : A.carrier s ⟶ B.carrier s :=
  SheafGraph.assemble (d s)

/-- Act by the component graph on each variable of the input tuple. -/
def onInputs (d : Family A B) {Γ : List σ.SortType} (U : Cᵒᵖ)
    (x : (sheafTuple A.carrier Γ).val.obj U) : (sheafTuple B.carrier Γ).val.obj U :=
  ⟨fun {s} i => SheafGraph.value (d s) U (x.get i)⟩

/-- The preservation equations at the primitive graph outputs. -/
structure Compatible (d : Family A B) : Prop where
  /-- Total outputs commute with the maps of inputs. -/
  total (f : σ.Total) (U : Cᵒᵖ) (x : (sheafTuple A.carrier (σ.totalArity f).inputs).val.obj U) :
    SheafGraph.value (d _) U (SheafGraph.value (A.total f) U x) =
      SheafGraph.value (B.total f) U (onInputs d U x)
  /-- Positive relation membership is preserved. -/
  relation (r : σ.Rel) (U : Cᵒᵖ) (x : (sheafTuple A.carrier (σ.relInputs r)).val.obj U) :
    Subtable.mem (A.relation r) U x → Subtable.mem (B.relation r) U (onInputs d U x)
  /-- A defined input is sent to a defined input. -/
  domain (p : σ.Partial) (U : Cᵒᵖ) (x : (sheafTuple A.carrier (σ.partialArity p).inputs).val.obj U) :
    Subtable.mem (A.domain p) U x → Subtable.mem (B.domain p) U (onInputs d U x)
  /-- Partial outputs commute on the source domain, using the previous implication. -/
  partialValue (p : σ.Partial) (U : Cᵒᵖ)
      (x : (sheafTuple A.carrier (σ.partialArity p).inputs).val.obj U)
      (h : Subtable.mem (A.domain p) U x) :
    SheafGraph.value (d _) U (SheafGraph.value (A.partialValue p) U ⟨x, h⟩) =
      SheafGraph.value (B.partialValue p) U ⟨onInputs d U x, domain p U x h⟩
  /-- Marked quantities are preserved on all inputs. -/
  quantity (q : σ.Quantity) (U : Cᵒᵖ)
      (x : (sheafTuple A.carrier (σ.quantityArity q).inputs).val.obj U) :
    SheafGraph.value (d _) U (SheafGraph.value (A.quantity q) U x) =
      SheafGraph.value (B.quantity q) U (onInputs d U x)

/-- Finite table morphisms of the second presentation. -/
abbrev Arrow (A B : Diagram σ J) := {d : Family A B // Compatible d}

/-- Assemble the family of graphs and recover the preservation diagrams. -/
def assembleHom (d : Arrow A B) : A.assemble ⟶ B.assemble where
  onSort := components d.val
  preservesTotal f := by
    ext U x
    exact d.property.total f U x
  preservesRelation r := fun U _ h => d.property.relation r U _ h
  preservesDomain p := fun U _ h => d.property.domain p U _ h
  preservesPartial p := by
    ext U x
    exact d.property.partialValue p U x.val x.property
  preservesQuantity q := by
    ext U x
    exact d.property.quantity q U x

/-- Equality of all natural transformations is detected on test sections. -/
theorem app_eq {F G : Sheaf J (Type u)} {f g : F ⟶ G} (h : f = g)
    (U : Cᵒᵖ) (x : F.val.obj U) : f.val.app U x = g.val.app U x :=
  congrArg (fun e : F ⟶ G => e.val.app U x) h

/-- A family giving the underlying components of any structure morphism
satisfies all the local equations. -/
theorem compatible_of_components (d : Family A B) (f : A.assemble ⟶ B.assemble)
    (h : f.onSort = components d) : Compatible d := by
  change SheafStructure.Hom _ _ at f
  rcases f with ⟨g, ht, hr, hd, hp, hq⟩
  change g = components d at h
  subst g
  exact ⟨fun t U x => app_eq (ht t) U x,
    fun r U _ hx => hr r U hx, fun p U _ hx => hd p U hx,
    fun p U x hx => app_eq (hp p) U ⟨x, hx⟩, fun q U x => app_eq (hq q) U x⟩

/-- Read the complete graph of a structure morphism, including all its
nonconstant components. -/
def readHom (f : A.assemble ⟶ B.assemble) : Arrow A B :=
  ⟨fun s => SheafGraph.read (f.onSort s),
    compatible_of_components _ f (funext fun s => (SheafGraph.assemble_read (f.onSort s)).symm)⟩

/-- A component of the assembled arrow uses exactly the prescribed table. -/
theorem assembleHom_app (d : Arrow A B) (s : σ.SortType) (U : Cᵒᵖ)
    (x : (A.carrier s).val.obj U) :
    ((assembleHom d).onSort s).val.app U x = SheafGraph.value (d.val s) U x := rfl

/-- Simplify `assembleHom (readHom f)` to the structure map `f`. -/
@[simp] theorem assembleHom_readHom (f : A.assemble ⟶ B.assemble) :
    assembleHom (readHom f) = f :=
  SheafStructure.Hom.ext (funext fun s => SheafGraph.assemble_read (f.onSort s))

/-- Simplify `readHom (assembleHom d)` to the original graph arrow `d`. -/
@[simp] theorem readHom_assembleHom (d : Arrow A B) : readHom (assembleHom d) = d :=
  Subtype.ext (funext fun s => SheafGraph.read_assemble (d.val s))

/-- Theorem 22.2a. The table arrows recover the entire semantic Hom. -/
def homEquiv (A B : Diagram σ J) : Arrow A B ≃ (A.assemble ⟶ B.assemble) :=
  ⟨assembleHom, readHom, readHom_assembleHom, assembleHom_readHom⟩

/-- Equality and relational composition preserve the primitive conditions. -/
instance : Category (Diagram σ J) where
  Hom := Arrow
  id A := readHom (𝟙 A.assemble)
  comp d e := readHom (assembleHom d ≫ assembleHom e)
  id_comp d := by rw [assembleHom_readHom, Category.id_comp, readHom_assembleHom]
  comp_id d := by rw [assembleHom_readHom, Category.comp_id, readHom_assembleHom]
  assoc d e f := by rw [assembleHom_readHom, assembleHom_readHom, Category.assoc]

/-- The identity table tests equality at each sort and test object. -/
theorem id_graph (A : Diagram σ J) (s : σ.SortType) (U : Cᵒᵖ) (x y : (A.carrier s).val.obj U) :
    ((𝟙 A : Arrow A A).val s).val.graph U x y ↔ x = y :=
  SheafGraph.mem_id_iff _ U x y

/-- The graph of the composite is the ordinary relational composite. -/
theorem comp_graph (d : A ⟶ B) (e : B ⟶ D) (s : σ.SortType) :
    (d ≫ e).val s = SheafGraph.comp (d.val s) (e.val s) := by
  change SheafGraph.read (SheafGraph.assemble (d.val s) ≫ SheafGraph.assemble (e.val s)) = _
  rw [SheafGraph.read_comp, SheafGraph.read_assemble, SheafGraph.read_assemble]

/-- Assembly on the actual category of local diagrams and graph morphisms. -/
def assembly (σ : Signature.{u}) (J : GrothendieckTopology C) :
    Diagram σ J ⥤ SheafStructure σ J where
  obj := assemble
  map := assembleHom
  map_id _ := assembleHom_readHom _
  map_comp _ _ := assembleHom_readHom _

/-- The inverse on Hom is the graph-reading construction. -/
def fullyFaithful (σ : Signature.{u}) (J : GrothendieckTopology C) :
    (assembly σ J).FullyFaithful where
  preimage := readHom
  map_preimage := assembleHom_readHom
  preimage_map := readHom_assembleHom

end

end SHIGURE.Reconstruction.SheafTables.Diagram
