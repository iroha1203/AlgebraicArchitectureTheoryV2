import Formal.SHIGURE.Part7.LocalReconstruction.CoverageEntries
import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction

/-! # Complete records of arbitrary morphisms (Section 19.6)

The independent reports on a comparison consist of membership bits on
each sort, source and candidate target. Forward preservation is stated
solely on related entries, without assuming any family of maps in advance.
It is equivalent to extension to one native morphism. There is no
invertibility hypothesis.

## Implementation notes

Read comparison reports as relations on potential input and output values.
Construction 22.1 then provides a map only after checking totality and functionality.
Assuming an initial function would bypass those tests, and requiring a bijection would
exclude general morphisms in §19.6.
-/

noncomputable section

universe u w

namespace SHIGURE.Reconstruction.Coverage.Maps

open CategoryTheory

variable {T : Theory.{u}} {I : Type w} {a b : LocalModel T}

/-- Each proposed source and target element has its own independent membership reports. -/
abbrev Records (I : Type w) (a b : LocalModel T) :=
  Reports I (fun _ : GraphSlot a.carrier b.carrier => Prop)

variable (D : Records I a b)

/-- The joined membership of a source-target pair. -/
def edge (s : T.signature.SortType) (x : a.carrier s) (y : b.carrier s) : Prop :=
  Seen D ⟨s,x,y⟩ True

/-- The graph test applied componentwise to a tuple. -/
def related {Γ : List T.signature.SortType} (x : Assignment a.carrier Γ)
    (y : Assignment b.carrier Γ) : Prop :=
  ∀ {s} (i : Var Γ s), edge D s (x i) (y i)

/-- All graph conditions and the three forward preservation tests. -/
structure Valid : Prop where
  total : ∀ s, GraphPresentation.IsTotal (edge D s)
  operation : ∀ (o : Operation T.signature) x y x' y',
    related D x x' → edge D o.arity.output y y' →
    Primitive.graph a.tables o x y → Primitive.graph b.tables o x' y'
  relation : ∀ r x x', related D x x' →
    x ∈ Primitive.relation a.tables r → x' ∈ Primitive.relation b.tables r
  domain : ∀ p x x', related D x x' →
    x ∈ Primitive.domain a.tables p → x' ∈ Primitive.domain b.tables p

/-- Every recorded bit, including explicit nonmembership, is respected. -/
def Fits (f : a ⟶ b) : Prop :=
  ∀ i k p, D i k p → f.table.tables.value k = p

variable {D} (h : Cover D)

/-- Coverage identifies a joined graph edge with the corresponding table bit. -/
theorem edge_iff (h : Cover D) (s : T.signature.SortType) (x y) :
    edge D s x y ↔ h.tables.value ⟨s,x,y⟩ := by
  rw [edge,h.seen_iff _ trivial]
  exact ⟨fun e => Eq.mpr e trivial,fun e => propext (iff_true_intro e)⟩

/-- Read all finite graph tables using totality on the full union. -/
def graph (g : Valid D) : MapTable a.carrier b.carrier where
  tables := h.tables
  total s := by
    have eq : edge D s = fun x y => h.tables.value ⟨s,x,y⟩ :=
      funext fun x => funext fun y => propext (edge_iff h s x y)
    exact eq ▸ g.total s

variable (g : Valid D)

/-- The recovered map selects an actual positive edge of the union. -/
theorem chosen (s : T.signature.SortType) (x : a.carrier s) :
    edge D s x ((graph h g).apply s x) :=
  (edge_iff h s _ _).mpr (((graph h g).graph_iff s x _).mpr rfl)

/-- Relatedness of tuples holds for the componentwise action of the recovered map. -/
theorem mapped {Γ : List T.signature.SortType} (x : Assignment a.carrier Γ) :
    related D x (x.map (graph h g).apply) :=
  fun _ => chosen h g _ _

/-- The comparison recovered from reports and independent tests. -/
def recover : a ⟶ b where
  table := graph h g
  operation o x y := g.operation o _ _ _ _ (mapped h g x) (chosen h g _ y)
  relation r x := g.relation r _ _ (mapped h g x)
  domain p x := g.domain p _ _ (mapped h g x)

/-- The recovered morphism realizes all reports, including recorded nonmembership. -/
theorem fits : Fits D (recover h g) := (h.unique _).mp rfl

namespace Fits

variable {f : a ⟶ b} (p : Fits D f)

include h p

/-- The graph of any realizing morphism agrees with the entire joined relation. -/
theorem graph_iff (s : T.signature.SortType) (x y) :
    edge D s x y ↔ f.table.graph s x y := by
  change edge D s x y ↔ f.table.tables.value ⟨s,x,y⟩
  rw [(h.unique _).mpr p]
  exact edge_iff h s x y

/-- A related tuple is uniquely the image under the specified comparison. -/
theorem tuple {Γ : List T.signature.SortType} {x : Assignment a.carrier Γ}
    {y : Assignment b.carrier Γ} (hy : related D x y) :
    x.map f.table.apply = y := by
  apply Assignment.ext
  intro s i
  exact (f.table.graph_iff _ _ _).mp ((p.graph_iff h _ _ _).mp (hy i))

/-- A genuine morphism realizing all observations implies the raw tests. -/
theorem valid : Valid D where
  total s := by
    have eq : edge D s = f.table.graph s :=
      funext fun x => funext fun y => propext (p.graph_iff h s x y)
    rw [eq]
    exact f.table.total s
  operation o x y x' y' hx hy e := by
    rw [← p.tuple h hx,← (f.table.graph_iff _ _ _).mp ((p.graph_iff h _ _ _).mp hy)]
    exact f.operation _ _ _ e
  relation r x x' hx e := by
    rw [← p.tuple h hx]
    exact f.relation _ _ e
  domain r x x' hx e := by
    rw [← p.tuple h hx]
    exact f.domain _ _ e

end Fits

include h in
/-- Coverage of every graph slot forces equality of two realizing comparisons. -/
theorem unique {f k : a ⟶ b} (p : Fits D f) (q : Fits D k) : f = k := by
  apply LocalModel.Hom.ext
  intro s x
  exact (f.table.graph_iff s x _).mp
    ((p.graph_iff h s x _).mp ((q.graph_iff h s x _).mpr ((k.table.graph_iff s x _).mpr rfl)))

/-- The full local Hom, including any noninvertible comparisons. -/
theorem local_iff (h : Cover D) :
    Valid D ↔ ∃! f : a ⟶ b, Fits D f :=
  ⟨fun q => ⟨recover h q,fits h q,fun _ p => unique h p (fits h q)⟩,
    fun ⟨_,p,_⟩ => p.valid h⟩

/-- All comparisons of the native models are recovered by Theorem 22.2. -/
theorem native_iff {A B : Model T} {D : Records I (LocalModel.read A) (LocalModel.read B)}
    (h : Cover D) :
    Valid D ↔ ∃! f : A ⟶ B, Fits D (LocalModel.readHom f) := by
  refine ⟨fun q => ?_,fun ⟨_,p,_⟩ => p.valid h⟩
  obtain ⟨f,hf,_⟩ := LocalModel.extension (A := A) (B := B) (recover h q)
  have p : Fits D (LocalModel.readHom f) := hf.symm ▸ fits h q
  exact ⟨f,p,fun _ r => LocalModel.separation (unique h r p)⟩

/-- Conversely every native arrow admits such an independent
decomposition into one-bit reports. -/
theorem split {A B : Model T} (f : A ⟶ B) :
    let D := Cover.singletons (LocalModel.readHom f).table.tables.value
    Cover D ∧ Valid D ∧ ∀ g : A ⟶ B, Fits D (LocalModel.readHom g) ↔ g = f := by
  let h := Cover.singleton_cover (LocalModel.readHom f).table.tables.value
  have p : Fits (Cover.singletons (LocalModel.readHom f).table.tables.value)
      (LocalModel.readHom f) := fun _ _ _ e => e.2
  exact ⟨h,p.valid h,fun _ => ⟨fun q => LocalModel.separation (unique h q p),fun e => e ▸ p⟩⟩

end SHIGURE.Reconstruction.Coverage.Maps
