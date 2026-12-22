import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFamilyTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeChanges

/-! # Primitive graphs for all input transports (Setting 22.4)

Identity and composition are tests on the graphs of a candidate functor.
The realization section over the input category and the moving-record
functors are instances of this description. The tables for β and the
selected input comparison specify both maps. The action on E and the
action on V use the given maps on the original sets of values.

## Implementation notes

Encode functors by object values and arrow graphs for Setting 22.4. Checking
identities and composition on those graphs allows their assembly before any solution
is known. Describing transport only by its effect on accepted objects would omit both
the comparison tests and the map on excluded values.
-/

noncomputable section

universe u v w z b h m k i j l n r s

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

/-- A proposed table before imposing preservation of identity and composition. -/
structure FunctorFields (X : Type u) [Category.{v} X] (Y : Type w) [Category.{z} Y] where
  /-- A named object for every input. -/
  objects : Tables (fun _ : X => Y)
  /-- The complete graph on every Hom. -/
  maps : MapTable (fun p : X × X => p.1 ⟶ p.2)
    (fun p => objects.value p.1 ⟶ objects.value p.2)

/-- The two functor tests, stated on the proposed graph entries. -/
structure FunctorFields.Valid {X : Type u} [Category.{v} X] {Y : Type w} [Category.{z} Y]
    (d : FunctorFields X Y) : Prop where
  /-- Each identity pair occurs. -/
  identity : ∀ x, d.maps.graph (x,x) (𝟙 x) (𝟙 (d.objects.value x))
  /-- Each pair of composable entries forces its composite entry. -/
  composition : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z)
    (F : d.objects.value x ⟶ d.objects.value y) (G : d.objects.value y ⟶ d.objects.value z),
    d.maps.graph (x,y) f F → d.maps.graph (y,z) g G → d.maps.graph (x,z) (f ≫ g) (F ≫ G)

/-- Primitive tables satisfying the two preservation equations. -/
abbrev FunctorTables (X : Type u) [Category.{v} X] (Y : Type w) [Category.{z} Y] :=
  {d : FunctorFields X Y // d.Valid}

namespace FunctorTables

variable {X : Type u} [Category.{v} X] {Y : Type w} [Category.{z} Y]

/-- The unique values of the arrow graphs respect identities and composition. -/
def assemble (d : FunctorTables X Y) : X ⥤ Y where
  obj := d.val.objects.value
  map {x y} f := d.val.maps.apply (x,y) f
  map_id x := (d.val.maps.graph_iff _ _ _).mp (d.property.identity x)
  map_comp f g := (d.val.maps.graph_iff _ _ _).mp
    (d.property.composition f g _ _ ((d.val.maps.graph_iff _ _ _).mpr rfl)
      ((d.val.maps.graph_iff _ _ _).mpr rfl))

/-- Reading on all objects and arrows, irrespective of the size of the input category. -/
def read (F : X ⥤ Y) : FunctorTables X Y where
  val := ⟨Tables.read F.obj, MapTable.read (fun _ f => F.map f)⟩
  property := ⟨F.map_id, fun f g _ _ h k => (F.map_comp f g).trans
    (congrArg₂ (fun a b => a ≫ b) h k)⟩

/-- Each named object is read directly from the table. -/
theorem object_entry (d : FunctorTables X Y) (x : X) :
    d.assemble.obj x = d.val.objects.value x := rfl

/-- Reading a proposed comparison checks the original graph slot. -/
theorem map_entry (d : FunctorTables X Y) {x y : X} (f : x ⟶ y)
    (g : d.assemble.obj x ⟶ d.assemble.obj y) :
    d.val.maps.graph (x,y) f g ↔ d.assemble.map f = g := d.val.maps.graph_iff _ _ _

/-- Recover a functor from its object table and its complete arrow graphs. -/
theorem assemble_read (F : X ⥤ Y) : (read F).assemble = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact ((read F).val.maps.graph_iff (x,y) f (F.map f)).mp rfl

/-- Read back all graph entries of a table satisfying the two functor tests. -/
theorem read_assemble (d : FunctorTables X Y) : read d.assemble = d := by
  apply Subtype.ext
  rcases d with ⟨⟨objects, maps⟩, _⟩
  obtain ⟨f,hf⟩ := (Tables.equiv _).surjective objects
  change Tables.read f = objects at hf
  subst objects
  change FunctorFields.mk (Tables.read f) (MapTable.read maps.apply) = _
  congr 1
  exact MapTable.read_apply _

/-- Every independently tested table is the reading of a unique functor. -/
def equivalence : (X ⥤ Y) ≃ FunctorTables X Y :=
  ⟨read,assemble,assemble_read,read_assemble⟩

end FunctorTables

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}

/-- The realization functor over the joint base. Its arrow at τ is the
actual comparison a(τ), including any change of coefficients. -/
def realization (R : Records.{b,h,v,u,w,m} U) : U ⥤ Grothendieck R.models where
  obj a := ⟨a,R.input a⟩
  map τ := ⟨τ,(R.mark τ).inv⟩
  map_id a := by
    refine SolutionFamily.hom_ext ?baseEq ?_
    case baseEq => rfl
    rw [eqToHom_refl,Category.id_comp]
    change (R.mark (𝟙 a)).inv = (R.models.mapId ⟨a⟩).hom.toNatTrans.app (R.input a)
    rw [← cancel_epi (R.mark (𝟙 a)).hom,Iso.hom_inv_id,R.unit]
  map_comp {a b c} τ σ := by
    refine SolutionFamily.hom_ext ?baseEq ?_
    case baseEq => rfl
    rw [eqToHom_refl,Category.id_comp]
    change (R.mark (τ ≫ σ)).inv =
      (R.models.mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app (R.input a) ≫
        (R.models.map σ.toLoc).toFunctor.map (R.mark τ).inv ≫ (R.mark σ).inv
    rw [← cancel_epi (R.mark (τ ≫ σ)).hom,Iso.hom_inv_id,reassoc_of% R.comp τ σ]
    simp only [← CategoryTheory.Functor.map_comp_assoc,Iso.hom_inv_id,
      CategoryTheory.Functor.map_id,Category.id_comp]

namespace Presentation

variable (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  (A : Evaluation.{b,h,v,u,w,m,k} R)

/-- The local functor on named inputs, reconstructed on all arrows. -/
def inputs {I : Type r} [Category.{s} I] (N : U ≌ I) :=
  FunctorTables.read (N.inverse ⋙ realization P.localRecords)

/-- Assembly of the input section gives the prescribed realization after changing names. -/
theorem inputs_assemble {I : Type r} [Category.{s} I] (N : U ≌ I) :
    (P.inputs N).assemble = N.inverse ⋙ realization P.localRecords :=
  FunctorTables.assemble_read _

variable {a b : U} (τ : a ⟶ b)

/-- All the comparisons of the moving record transport T. -/
def transport := FunctorTables.read (P.localRecords.changes.map τ.toLoc).toFunctor

/-- The moving-record functor is the original transport between the two component readings. -/
theorem transport_assemble : (P.transport τ).assemble =
    (P.record a).inverse ⋙ (R.changes.map τ.toLoc).toFunctor ⋙ (P.record b).functor :=
  (FunctorTables.assemble_read _).trans (P.record_map τ)

/-- The input comparison is recorded with both inverse laws. -/
def realizationMark :=
  Changes.identification _ _ ((P.localRecords.mark τ).symm)

/-- The comparison β on all transported records. -/
def endpointMarks := Tables.read fun x : P.records a =>
  Changes.identification _ _ ((P.localRecords.endpoint.naturality τ).app x)

/-- The full evaluation action, before restricting to allowed values. -/
def valueGraph : MapTable (fun _ : Unit => A.values.obj a) (fun _ => A.values.obj b) :=
  MapTable.read fun _ => A.values.map τ

/-- The restricted action is defined using the forward membership law. -/
def allowedGraph : MapTable (fun _ : Unit => A.allowed.obj a) (fun _ => A.allowed.obj b) :=
  MapTable.read fun _ x => ⟨A.values.map τ x.val,A.allowed.map τ x.property⟩

/-- Forgetting allowed membership commutes with the transport of the observed value. -/
theorem allowed_value (x : A.allowed.obj a) :
    ((allowedGraph A τ).apply () x).val = (valueGraph A τ).apply () x.val := by
  rw [allowedGraph,valueGraph,MapTable.apply_read,MapTable.apply_read]

/-- Reading the identity and composite on E gives the actual functor laws. -/
theorem value_id (x : A.values.obj a) :
    (valueGraph A (𝟙 a)).apply () x = x := by
  rw [valueGraph,MapTable.apply_read,FunctorToTypes.map_id_apply]

/-- The value graph of a composite acts by the two successive value maps. -/
theorem value_comp {c : U} (σ : b ⟶ c) (x : A.values.obj a) :
    (valueGraph A (τ ≫ σ)).apply () x =
      (valueGraph A σ).apply () ((valueGraph A τ).apply () x) := by
  simp only [valueGraph,MapTable.apply_read,FunctorToTypes.map_comp_apply]

/-- The same equations hold on V even without any inverse coefficient arrow. -/
theorem allowed_id (x : A.allowed.obj a) :
    (allowedGraph A (𝟙 a)).apply () x = x := by
  apply Subtype.ext
  rw [allowed_value,value_id]

/-- The composite action on allowed values stays in the specified subfunctor. -/
theorem allowed_comp {c : U} (σ : b ⟶ c) (x : A.allowed.obj a) :
    (allowedGraph A (τ ≫ σ)).apply () x =
      (allowedGraph A σ).apply () ((allowedGraph A τ).apply () x) := by
  apply Subtype.ext
  rw [allowed_value,allowed_value,allowed_value,value_comp]

/-- Equation (20.2a) holds as a test on the actual primitive value graph. -/
theorem transported (x : P.Fixed a) :
    (valueGraph A τ).graph () (((P.tables A a).evaluation.obj x).as)
      (((P.tables A b).evaluation.obj ((P.localRecords.carry τ).obj x)).as) :=
  (P.natural A τ x).symm

end Presentation

end SHIGURE.Reconstruction.Relative
