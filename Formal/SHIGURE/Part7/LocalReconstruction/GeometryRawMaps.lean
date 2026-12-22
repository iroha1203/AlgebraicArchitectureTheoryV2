import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCharts
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCoverage
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRings

/-! # Fixed and explicit raw comparisons (Example 22.2b)

## Implementation notes

In the fixed mode there is precisely the proposition of equality of the
transported declarations, lifted to the universe of the alternative mode.
There is no variable, local-data or relation map to choose. In the explicit
mode every such map and its inverse have their own independent graph rows.
The coefficient part in both cases is a directed homomorphism.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

/-- The two raw comparison conventions. -/
inductive Mode
  /-- Fix the transported raw presentation by equality. -/
  | fixed
  /-- Retain all coordinate and realization bijections. -/
  | explicit

/-- Independent bijections before checking labels or equations. -/
structure Renaming {L : Type u} (A B : Names L) where
  /-- The variable correspondence. -/
  variableMap : A.Coord ≃ B.Coord
  /-- Each variable has its own dependent local-data comparison. -/
  data : ∀ i, A.LocalData i ≃ B.LocalData (variableMap i)
  /-- Relation indices remain distinct, even when two polynomials agree. -/
  relation : A.Relation ≃ B.Relation

namespace Renaming

variable {L : Type u} {A B D : Names L}

/-- Choose the coordinate output from its graph before consulting the local-data graphs. -/
def rows (A B : Names L) : Rows (Renaming A B) :=
  (((Rows.bijection A.Coord B.Coord).next
    (V := fun f => ∀ i, A.LocalData i ≃ B.LocalData (f i))
    (fun f => Rows.family fun i => Rows.bijection (A.LocalData i) (B.LocalData (f i)))).pair
      (Rows.bijection A.Relation B.Relation)).pack
    { toFun := fun t => ⟨t.1.1, t.1.2, t.2⟩
      invFun := fun e => (⟨e.variableMap, e.data⟩, e.relation)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The identity acts on every variable, datum and generator. -/
def identity (A : Names L) : Renaming A A :=
  ⟨Equiv.refl _, fun _ => Equiv.refl _, Equiv.refl _⟩

/-- Composition of renamings, retaining the inverse directions. -/
def comp (f : Renaming A B) (g : Renaming B D) : Renaming A D :=
  ⟨f.variableMap.trans g.variableMap, fun i => (f.data i).trans (g.data _),
    f.relation.trans g.relation⟩

/-- Equality of declarations gives the canonical identity transport. -/
def cast (e : A = B) : Renaming A B := e ▸ identity A

end Renaming

namespace Mode

variable {L : Type u} {A B D H : Names L}

/-- The fixed comparison has only a proof, while the explicit one has three graph families. -/
def Link (m : Mode) (A B : Names L) : Type u :=
  match m with
  | .fixed => ULift.{u} (PLift (A = B))
  | .explicit => Renaming A B

/-- Local data of a raw comparison, before checking the two polynomial squares. -/
def rows (m : Mode) (A B : Names L) : Rows.{u,u} (m.Link A B) :=
  match m with
  | .fixed => ⟨ULift.{u} (PLift (A = B)), Equiv.refl _⟩
  | .explicit => Renaming.rows A B

/-- Read off a renaming in each mode, canonical in the fixed case. -/
def rename (m : Mode) : m.Link A B → Renaming A B :=
  match m with
  | .fixed => fun h => Renaming.cast h.down.down
  | .explicit => id

/-- No additional choice occurs in an equality-fixed comparison. -/
theorem fixed_unique (f g : Link .fixed A B) : f = g := by
  obtain ⟨⟨_⟩⟩ := f
  obtain ⟨⟨_⟩⟩ := g
  rfl

/-- The raw identity for either mode. -/
def identity (m : Mode) (A : Names L) : m.Link A A :=
  match m with
  | .fixed => ⟨⟨rfl⟩⟩
  | .explicit => Renaming.identity _

/-- Composition by transitivity of equality or by composition of all the bijections. -/
def comp (m : Mode) : m.Link A B → m.Link B D → m.Link A D :=
  match m with
  | .fixed => fun f g => ⟨⟨f.down.down.trans g.down.down⟩⟩
  | .explicit => Renaming.comp

/-- The identity induces the canonical renaming. -/
theorem rename_identity (m : Mode) (A : Names L) :
    m.rename (m.identity A) = Renaming.identity A := by cases m <;> rfl

/-- Reading a composed link recovers the composite on coordinates, data and relations. -/
theorem rename_comp (m : Mode) (f : m.Link A B) (g : m.Link B D) :
    m.rename (m.comp f g) = (m.rename f).comp (m.rename g) := by
  cases m with
  | fixed =>
    obtain ⟨⟨e⟩⟩ := f
    obtain ⟨⟨h⟩⟩ := g
    subst B D
    rfl
  | explicit => rfl

/-- Left unit for either convention. -/
theorem id_comp (m : Mode) (f : m.Link A B) : m.comp (m.identity A) f = f := by
  cases m <;> rfl

/-- Right unit for either convention. -/
theorem comp_id (m : Mode) (f : m.Link A B) : m.comp f (m.identity B) = f := by
  cases m <;> rfl

/-- Associativity for either convention, with all local-data types reindexed. -/
theorem assoc (m : Mode) (f : m.Link A B) (g : m.Link B D) (k : m.Link D H) :
    m.comp (m.comp f g) k = m.comp f (m.comp g k) := by cases m <;> rfl

end Mode

/-- The two raw comparison components, with only the names of the charts fixed. -/
structure RawMap (m : Mode) {L C D : Type u} {E : C → C → Type u} {F : D → D → Type u}
    (f : OnArrows E F) (N : C → Names L) (M : D → Names L)
    (R S : Type v) [CommRing R] [CommRing S] where
  /-- No inverse coefficient map is assumed. -/
  coefficient : R →+* S
  /-- The declaration comparison at each actual context. -/
  link : ∀ i, m.Link (N i) (M (f.obj i))

namespace RawMap

variable {m : Mode} {L C D H : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u} {f : OnArrows E F} {g : OnArrows F G}
  {N : C → Names L} {M : D → Names L} {K : H → Names L}
  {R S T : Type v} [CommRing R] [CommRing S] [CommRing T]

/-- Read all the directed coefficient slots and exactly the link slots of the chosen convention. -/
def rows (m : Mode) (f : OnArrows E F) (N : C → Names L) (M : D → Names L)
    (R S : Type v) [CommRing R] [CommRing S] : Rows (RawMap m f N M R S) :=
  ((RingData.hom R S).pair (Rows.family fun i => m.rows (N i) (M (f.obj i)))).pack
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.coefficient, a.link)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The actual comparison at a context, including the canonical one in the fixed case. -/
def atChart (a : RawMap m f N M R S) (i : C) : Renaming (N i) (M (f.obj i)) :=
  m.rename (a.link i)

/-- Identity on the coefficient ring and on each declaration. -/
def identity (m : Mode) (E : C → C → Type u) (N : C → Names L)
    (R : Type v) [CommRing R] : RawMap m (OnArrows.identity E) N N R R :=
  ⟨RingHom.id _, fun i => m.identity (N i)⟩

/-- Componentwise raw comparison. -/
def comp (a : RawMap m f N M R S) (b : RawMap m g M K S T) :
    RawMap m (f.comp g) N K R T :=
  ⟨b.coefficient.comp a.coefficient, fun i => m.comp (a.link i) (b.link _)⟩

/-- Each chart sees the composite of all coordinate and local-data comparisons. -/
theorem atChart_comp (a : RawMap m f N M R S) (b : RawMap m g M K S T) (i : C) :
    (a.comp b).atChart i = (a.atChart i).comp (b.atChart (f.obj i)) :=
  m.rename_comp _ _

end RawMap

end SHIGURE.Reconstruction.Geometry
