import Formal.SHIGURE.Part7.LocalReconstruction.CoverageMaps
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagramGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedRows

/-! # The fixed diagram in a complete relative record (Section 19.6)

Recover the prescribed diagram from object and edge reports. Check the
two graphs of the chosen identification separately on every sort, then
test both composites and naturality on the joined relations. This gives
an actual completion with its specified natural isomorphism and every
comparison over the fixed diagram.

## Implementation notes

In Definition 8.11 the specified identification is a natural isomorphism. Two
arbitrary families of realizing arrows may individually pass the preservation tests
yet fail the inverse or naturality equations. Both families therefore remain in the
§19.6 records through all these tests.
-/

noncomputable section

universe u v w z i j k l r s

namespace SHIGURE.Reconstruction.Coverage.Fixed

open CategoryTheory ConstrainedChanges Relative

variable {X : Type u} [Category.{v} X] {Y : Type w} [Category.{z} Y]
  {I : Type i} {J : Type j}

/-- First join the vertex names. The endpoints of every possible edge
are then given without any preassigned functor. -/
structure Diagram (I : Type i) (J : Type j) (X : Type u) [Category.{v} X]
    (Y : Type w) [Category.{z} Y] where
  vertices : Reports I (fun _ : X => Y)
  cover : Cover vertices
  edges : Reports J (fun _ : GraphSlot (fun p : X × X => p.1 ⟶ p.2)
    (fun p => cover.tables.value p.1 ⟶ cover.tables.value p.2) => Prop)
  complete : Cover edges

namespace Diagram

variable (d : Diagram I J X Y)

/-- The joined table checks each possible image of an arrow between the recovered vertices. -/
def edge {x y : X} (f : x ⟶ y) (g : d.cover.tables.value x ⟶ d.cover.tables.value y) : Prop :=
  d.complete.tables.value ⟨(x,y),f,g⟩

/-- The graph version of the two functor laws is tested before constructing the diagram. -/
structure Valid : Prop where
  total : ∀ x y, GraphPresentation.IsTotal (d.edge (x := x) (y := y))
  identity : ∀ x, d.edge (𝟙 x) (𝟙 _)
  comp : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z) F G,
    d.edge f F → d.edge g G → d.edge (f ≫ g) (F ≫ G)

variable {d} (h : d.Valid)

/-- Construction 22.1 on each edge, with the actual relations of the
diagram category imposed before assembly. -/
def Valid.tables : FunctorTables X Y where
  val := ⟨d.cover.tables, ⟨d.complete.tables, fun p => h.total p.1 p.2⟩⟩
  property := ⟨h.identity, h.comp⟩

/-- Recover the actual diagram from the validated functor table of Setting 22.4. -/
def Valid.assemble : X ⥤ Y := h.tables.assemble

/-- Assembly keeps every reported vertex name. -/
theorem Valid.vertex (i : I) (x : X) (y : Y) (e : d.vertices i x y) :
    h.assemble.obj x = y := d.cover.in_report i x trivial y e

/-- The assembled arrow is precisely the arrow selected by the joined reports. -/
theorem Valid.arrow {x y : X} (f : x ⟶ y)
    (g : d.cover.tables.value x ⟶ d.cover.tables.value y) :
    h.assemble.map f = g ↔ Seen d.edges ⟨(x,y),f,g⟩ True := by
  change h.tables.val.maps.apply (x,y) f = g ↔ _
  rw [← h.tables.val.maps.graph_iff,d.complete.seen_iff _ trivial]
  exact ⟨fun e => propext (iff_true_intro e),fun e => Eq.mpr e trivial⟩

/-- The reconstructed functor realizes exactly the prescribed data. -/
theorem Valid.unique :
    ∃! F : X ⥤ Y, FunctorTables.read F = h.tables :=
  ⟨h.assemble,FunctorTables.read_assemble _,fun _ e =>
    FunctorTables.equivalence.injective (e.trans (FunctorTables.read_assemble _).symm)⟩

end Diagram

variable {T : Theory.{w}} {F G : X ⥤ LocalModel T}

/-- Independent partial reports on both directions of the fixed identification. -/
structure Gluing (I : Type i) (J : Type j) (F G : X ⥤ LocalModel T) where
  forward : ∀ x, Maps.Records I (F.obj x) (G.obj x)
  backward : ∀ x, Maps.Records J (G.obj x) (F.obj x)
  covered : ∀ x, Cover (forward x)
  coveredInv : ∀ x, Cover (backward x)

namespace Gluing

variable (t : Gluing I J F G)

/-- These are tests on the joined relations, including preservation
in each direction. There is no choice of an isomorphism in these data. -/
structure Valid : Prop where
  forward : ∀ x, Maps.Valid (t.forward x)
  backward : ∀ x, Maps.Valid (t.backward x)
  left : ∀ x s a b c, Maps.edge (t.forward x) s a b →
    Maps.edge (t.backward x) s b c → c = a
  right : ∀ x s a b c, Maps.edge (t.backward x) s a b →
    Maps.edge (t.forward x) s b c → c = a
  natural : ∀ {x y : X} (f : x ⟶ y) s a b, Maps.edge (t.forward x) s a b →
    Maps.edge (t.forward y) s ((F.map f).table.apply s a) ((G.map f).table.apply s b)

/-- A natural isomorphism realizes the two recorded directions at every vertex. -/
def Fits (α : F ≅ G) : Prop :=
  ∀ x, Maps.Fits (t.forward x) (α.hom.app x) ∧ Maps.Fits (t.backward x) (α.inv.app x)

variable {t} (h : t.Valid)

/-- The two functional graph axioms and composite tests supply the two
inverse equations as equalities of actual local arrows. -/
def Valid.atVertex (x : X) : F.obj x ≅ G.obj x where
  hom := Maps.recover (t.covered x) (h.forward x)
  inv := Maps.recover (t.coveredInv x) (h.backward x)
  hom_inv_id := by
    apply LocalModel.hom_ext
    intro s a
    rw [LocalModel.comp_apply,LocalModel.id_apply]
    exact h.left x s a _ _ (Maps.chosen (t.covered x) (h.forward x) _ _)
      (Maps.chosen (t.coveredInv x) (h.backward x) _ _)
  inv_hom_id := by
    apply LocalModel.hom_ext
    intro s a
    rw [LocalModel.comp_apply,LocalModel.id_apply]
    exact h.right x s a _ _ (Maps.chosen (t.coveredInv x) (h.backward x) _ _)
      (Maps.chosen (t.covered x) (h.forward x) _ _)

/-- The assembled maps form the specified natural isomorphism. -/
def Valid.assemble : F ≅ G :=
  NatIso.ofComponents h.atVertex (by
    intro x y f
    apply LocalModel.hom_ext
    intro s a
    rw [LocalModel.comp_apply,LocalModel.comp_apply]
    apply ((h.atVertex y).hom.table.graph_iff _ _ _).mp
    apply ((Maps.fits (t.covered y) (h.forward y)).graph_iff (t.covered y) _ _ _).mp
    exact h.natural f _ _ _ (Maps.chosen (t.covered x) (h.forward x) s a))

/-- The assembled natural identification realizes all forward and inverse reports. -/
theorem Valid.fits : t.Fits h.assemble :=
  fun x => ⟨Maps.fits (t.covered x) (h.forward x),Maps.fits (t.coveredInv x) (h.backward x)⟩

variable {α : F ≅ G} (p : t.Fits α)

/-- Translate a positive edge in a covered report to equality of the actual output value. -/
private theorem apply_iff {a b : LocalModel T} {D : Maps.Records I a b} (c : Cover D)
    {g : a ⟶ b} (q : Maps.Fits D g) (s x y) :
    Maps.edge D s x y ↔ g.table.apply s x = y :=
  (q.graph_iff c _ _ _).trans (g.table.graph_iff _ _ _)

include p in
/-- The two inverse laws and naturality of a realizing isomorphism imply the raw graph tests. -/
theorem Fits.valid : t.Valid where
  forward x := (p x).1.valid (t.covered x)
  backward x := (p x).2.valid (t.coveredInv x)
  left x s a b c e f := by
    rw [← (apply_iff (t.coveredInv x) (p x).2 _ _ _).mp f,
      ← (apply_iff (t.covered x) (p x).1 _ _ _).mp e,
      ← LocalModel.comp_apply,α.hom_inv_id_app,LocalModel.id_apply]
  right x s a b c e f := by
    rw [← (apply_iff (t.covered x) (p x).1 _ _ _).mp f,
      ← (apply_iff (t.coveredInv x) (p x).2 _ _ _).mp e,
      ← LocalModel.comp_apply,α.inv_hom_id_app,LocalModel.id_apply]
  natural {x y} f s a b e := by
    rw [apply_iff (t.covered y) (p y).1,← (apply_iff (t.covered x) (p x).1 _ _ _).mp e,
      ← LocalModel.comp_apply,← LocalModel.comp_apply,α.hom.naturality]

/-- The identification tests characterize existence and uniqueness of a realizing natural
isomorphism. -/
theorem valid_iff (t : Gluing I J F G) :
    t.Valid ↔ ∃! α : F ≅ G, t.Fits α := by
  refine ⟨fun h => ⟨h.assemble,h.fits,?_⟩,fun ⟨_,e,_⟩ => e.valid⟩
  intro α p
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact Maps.unique (t.covered x) (p x).1 (h.fits x).1

end Gluing

variable {K : Type k} [Category.{l} K] (ι : K ⥤ X) (D : X ⥤ LocalModel T)
  {A : Type r} {B : Type s} {d : Diagram A B K (LocalModel T)} (h : d.Valid)
  {g : Gluing I J (ι ⋙ D) h.assemble} (p : g.Valid)

/-- The recovered fixed part and the two recovered comparison graphs
give a genuine object of the Chapter 8 completion groupoid. -/
def completion : DiagramCompletion ι h.assemble :=
  diagramCompletionObj ι h.assemble D p.assemble

/-- The completion of Definition 8.11 has exactly the chosen identification read from the
reports. -/
theorem identification :
    g.Fits (fixedIdentification ι h.assemble (completion ι D h p)) := p.fits

/-- Pass to native diagrams. The comparison recovers all arrows respecting
this particular identification, including its automorphisms. -/
def native :
    DiagramCompletion ι h.assemble ≌ DiagramCompletion ι (h.assemble ⋙ LocalModel.assembly T) :=
  let N := (Cat.equivOfIso (LocalModel.modelIso T)).symm
  (Row.ofEquivalence N).completion ι h.assemble _ (Iso.refl _)

/-- Every native completion is read back on the given diagram. The
comparison at the fixed part is the lift along its own counit. -/
theorem native_inverse (x : DiagramCompletion ι (h.assemble ⋙ LocalModel.assembly T)) :
    let y := (native ι h).inverse.obj x
    y.fst.of = x.fst.of ⋙ LocalModel.reading T ∧
      CategoryTheory.Functor.isoWhiskerLeft ι (((native ι h).counit.app x).fst).iso ≪≫
        fixedIdentification ι _ x =
          (CategoryTheory.Functor.associator ι y.fst.of (LocalModel.assembly T)).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (fixedIdentification ι h.assemble y) (LocalModel.assembly T) ≪≫
              Iso.refl (h.assemble ⋙ LocalModel.assembly T) :=
  let N := Row.ofEquivalence (Cat.equivOfIso (LocalModel.modelIso T)).symm
  ⟨rfl, N.completion_identification ι h.assemble _ (Iso.refl _) x⟩

/-- Both directions of the fixed identification assemble on each vertex. -/
theorem native_identification (x : K) :
    let α := fixedIdentification ι (h.assemble ⋙ LocalModel.assembly T)
      ((native ι h).functor.obj (completion ι D h p))
    α.hom.app x = LocalModel.assembleHom (p.assemble.hom.app x) ∧
      α.inv.app x = LocalModel.assembleHom (p.assemble.inv.app x) := by
  have e := Diagrams.identification ι h.assemble (LocalModel.assembly T) (Iso.refl _)
    (completion ι D h p) x
  exact ⟨e.1.trans (Category.comp_id _),e.2.trans (Category.id_comp _)⟩

/-- The native fixed maps have exactly the reported graphs, in both
directions and at every sort of every fixed vertex. -/
theorem native_graph (x : K) (s : T.signature.SortType)
    (a : (D.obj (ι.obj x)).carrier s) (b : (h.assemble.obj x).carrier s) :
    let α := fixedIdentification ι (h.assemble ⋙ LocalModel.assembly T)
      ((native ι h).functor.obj (completion ι D h p))
    (Maps.edge (g.forward x) s a b ↔ (α.hom.app x).hom.onSort s a = b) ∧
      (Maps.edge (g.backward x) s b a ↔ (α.inv.app x).hom.onSort s b = a) := by
  have e := native_identification ι D h p x
  dsimp only
  rw [e.1,e.2]
  exact ⟨((p.fits x).1.graph_iff (g.covered x) s a b).trans
      ((p.assemble.hom.app x).table.graph_iff s a b),
    ((p.fits x).2.graph_iff (g.coveredInv x) s b a).trans
      ((p.assemble.inv.app x).table.graph_iff s b a)⟩

/-- The native-model equivalence preserves and reflects every comparison of completions. -/
theorem native_all (x y : DiagramCompletion ι h.assemble) :
    Function.Bijective (fun f : x ⟶ y => (native ι h).functor.map f) :=
  (native ι h).fullyFaithfulFunctor.homEquiv.bijective

end SHIGURE.Reconstruction.Coverage.Fixed
