import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathEquations

/-! # Reading the short connection tuples of Theorem E.6

## Implementation notes

At length zero the state and its two different identifications are the full
record. At positive length the list of witnessed steps, adjacent connections
and two external isomorphisms omits the particular intermediate representatives
of §8.4. We split each connection at the target of the preceding step. Reading
this splitting recovers the short tuple exactly. In the opposite direction a
canonical isomorphism fixes every step comparison in both directions.

For exact recovery of a named finite family we use the complete rows of
`rowsEquiv`. The canonical splitting need not be a member of that family
when an additional test depends on the intermediate representatives.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
  SHIGURE.AdmissiblePathsCosts

universe c ch e eh

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]
    {F : E ⥤ ChangeGroupoid C} {a b : C}

section Zero

/-- Zero steps retain a single state and both identifications with the fixed endpoints. -/
def atRest (F : E ⥤ ChangeGroupoid C) (v : C) (α : v ≅ a) (β : v ≅ b) :
    Between F a b 0 :=
  (stationaryEquiv F a b).symm ⟨v, α, β⟩

/-- The two isomorphisms, even at the same location, are recovered separately. -/
theorem read_atRest (F : E ⥤ ChangeGroupoid C) (v : C) (α : v ≅ a) (β : v ≅ b) :
    (atRest F v α β).fst.vertex 0 = Core.mk v ∧
      generalFixedIdentification (atRest F v α β) false = α ∧
      generalFixedIdentification (atRest F v α β) true = β :=
  ⟨rfl, rfl, rfl⟩

/-- At length zero the reverse reconstruction is an equality of actual paths. -/
theorem atRest_read (x : Between F a b 0) :
    atRest F (x.fst.vertex 0).of (generalFixedIdentification x false)
      (generalFixedIdentification x true) = x :=
  (stationaryEquiv F a b).symm_apply_apply x

end Zero

/-- The shorter positive-length tuple of Theorem E.6 consists of the witnessed
rules, all adjacent connection isomorphisms, and the two endpoint identifications. -/
abbrev Connections (F : E ⥤ ChangeGroupoid C) (a b : C) (n : ℕ) :=
  Σ e : Fin (n + 1) → E,
    (∀ i : Fin n, (F.obj (e i.castSucc)).of.right ≅ (F.obj (e i.succ)).of.left) ×
    ((F.obj (e 0)).of.left ≅ a) × ((F.obj (e (Fin.last n))).of.right ≅ b)

variable {n : ℕ}

/-- Read the shorter tuple from the complete repeated pullback. -/
def connections (x : Between F a b (n + 1)) : Connections F a b n :=
  ⟨x.fst.edge, connection x, initialIso x, finalIso x⟩

namespace Connections

variable (z : Connections F a b n)

/-- Use the source of the first step, then each target in order. -/
def vertex : Fin (n + 1 + 1) → C :=
  Fin.cases (F.obj (z.1 0)).of.left (fun i => (F.obj (z.1 i)).of.right)

/-- At each interior time the new source leg is the original adjacent connection. -/
def sourceLeg : ∀ i : Fin (n + 1), z.vertex i.castSucc ≅ (F.obj (z.1 i)).of.left :=
  Fin.cases (Iso.refl _) (fun i => z.2.1 i)

/-- Split each connection at the preceding target, retaining both external pins. -/
def split : Between F a b (n + 1) :=
  generalFixedPathObj F (n + 1) (position (n + 1)) (fixed a b)
    { vertex := fun i => ⟨z.vertex i⟩
      edge := z.1
      sourceIso := z.sourceLeg
      targetIso := fun _ => Iso.refl _ }
    (fun | false => z.2.2.1 | true => z.2.2.2)

/-- Each step occurrence retains its actual one-step record. -/
theorem split_edge (i : Fin (n + 1)) : z.split.fst.edge i = z.1 i := rfl

/-- Reading the composite of the two incidences recovers the chosen connection. -/
theorem split_connection (i : Fin n) : connection z.split i = z.2.1 i :=
  Iso.ext (Category.id_comp (z.2.1 i).hom)

/-- The initial isomorphism of the split path is the original one. -/
theorem split_initial : initialIso z.split = z.2.2.1 :=
  Iso.ext (Category.id_comp z.2.2.1.hom)

/-- The final isomorphism of the split path is the original one. -/
theorem split_final : finalIso z.split = z.2.2.2 :=
  Iso.ext (Category.id_comp z.2.2.2.hom)

/-- Theorem E.6. Every positive-length connection tuple has an actual path lift. -/
theorem connections_split : connections z.split = z :=
  Sigma.ext rfl (heq_of_eq (Prod.ext (funext z.split_connection)
    (Prod.ext z.split_initial z.split_final)))

end Connections

variable (x y : Between F a b (n + 1))

/-- From the canonical splitting to the recorded one, all step comparisons are identities. -/
def splitToOriginal : (connections x).split ⟶ x :=
  assembleHom _ (fromSteps_compatible (x := (connections x).split) (y := x)
    (fun i => 𝟙 (x.fst.edge i)) (by
      intro i
      change (F.map (𝟙 (x.fst.edge i.castSucc))).iso.hom.right ≫ (connection x i).hom =
        (connection (connections x).split i).hom ≫ (F.map (𝟙 (x.fst.edge i.succ))).iso.hom.left
      rw [F.map_id, F.map_id, Connections.split_connection]
      exact (Category.id_comp (connection x i).hom).trans (Category.comp_id _).symm)
    (by
      change (F.map (𝟙 (x.fst.edge 0))).iso.hom.left ≫ (initialIso x).hom =
        (initialIso (connections x).split).hom
      rw [F.map_id, Connections.split_initial]
      exact Category.id_comp (initialIso x).hom)
    (by
      change (F.map (𝟙 (x.fst.edge (Fin.last n)))).iso.hom.right ≫ (finalIso x).hom =
        (finalIso (connections x).split).hom
      rw [F.map_id, Connections.split_final]
      exact Category.id_comp (finalIso x).hom))

/-- The reverse comparison also leaves every witnessed step fixed. -/
def originalToSplit : x ⟶ (connections x).split :=
  assembleHom _ (fromSteps_compatible (x := x) (y := (connections x).split)
    (fun i => 𝟙 (x.fst.edge i)) (by
      intro i
      rw [F.map_id, F.map_id, Connections.split_connection]
      exact (Category.id_comp (connection x i).hom).trans (Category.comp_id _).symm)
    (by
      rw [F.map_id, Connections.split_initial]
      exact Category.id_comp (initialIso x).hom)
    (by
      rw [F.map_id, Connections.split_final]
      exact Category.id_comp (finalIso x).hom))

/-- Theorem E.6. The reverse round trip for the shorter presentation recovers
the complete §8.4 path up to a specified isomorphism fixing every rule. -/
def splitIso : (connections x).split ≅ x where
  hom := splitToOriginal x
  inv := originalToSplit x
  hom_inv_id := hom_ext_steps (fun i => Category.id_comp (𝟙 (x.fst.edge i)))
  inv_hom_id := hom_ext_steps (fun i => Category.id_comp (𝟙 (x.fst.edge i)))

/-- Both directions act identically on every step of the original path. -/
theorem splitIso_edge (i : Fin (n + 1)) :
    (splitIso x).hom.fst.edge i = 𝟙 (x.fst.edge i) ∧
      (splitIso x).inv.fst.edge i = 𝟙 (x.fst.edge i) :=
  ⟨rfl, rfl⟩

/-- Two splittings of the same connection tuple are isomorphic in the actual
path groupoid over the two original fixed endpoints. -/
def compareSplittings (h : connections x = connections y) : x ≅ y :=
  (splitIso x).symm ≪≫ eqToIso (congrArg Connections.split h) ≪≫ splitIso y

/-- Transporting a tuple of connections transports its steps along the very same equality. -/
theorem Connections.transport {z w : Connections F a b n} (h : z = w) (i : Fin (n + 1)) :
    (eqToHom (congrArg Connections.split h)).fst.edge i =
      eqToHom (congrArg (fun u => u.1 i) h) := by
  subst w
  rfl

/-- Comparing different splittings changes only the chosen intermediate representatives.
Even the rule comparisons are identities up to transport of their dependent types. -/
theorem compareSplittings_edge (h : connections x = connections y) (i : Fin (n + 1)) :
    (compareSplittings x y h).hom.fst.edge i = eqToHom (congrArg (fun u => u.1 i) h) ∧
    (compareSplittings x y h).inv.fst.edge i = eqToHom (congrArg (fun u => u.1 i) h.symm) := by
  constructor
  · change 𝟙 (x.fst.edge i) ≫
      ((eqToHom (congrArg Connections.split h)).fst.edge i ≫ 𝟙 (y.fst.edge i)) = _
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (Connections.transport h i))
  · change (𝟙 (y.fst.edge i) ≫
      (eqToHom (congrArg Connections.split h.symm)).fst.edge i) ≫ 𝟙 (x.fst.edge i) = _
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (Connections.transport h.symm i))

/-- Fixing these transported components singles out the comparison uniquely. -/
theorem compareSplittings_unique (h : connections x = connections y) (f : x ⟶ y)
    (hf : ∀ i, f.fst.edge i = eqToHom (congrArg (fun u => u.1 i) h)) :
    f = (compareSplittings x y h).hom :=
  hom_ext_steps (fun i => (hf i).trans (compareSplittings_edge x y h i).1.symm)

/-- The short tuple forgets no cost, since the two presentations have the
same witnessed step at every time. -/
theorem split_cost (c : StepCost E) :
    pathCost c (connections x).split.fst = pathCost c x.fst := rfl

end SHIGURE.TimedPaths
