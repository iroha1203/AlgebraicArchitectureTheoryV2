import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # Paths with independent model and witness universes (§8.4)

## Implementation notes

The coefficient and model categories are often locally small rather than small
in the state universe. A single finite-indexed record avoids packaging every
length into a universe-fixed carrier: vertices, witnessed edges, and endpoint
isomorphisms retain their own universes. No state type or comparison is lifted.
The resulting groupoid is compared explicitly with mathlib categorical
pullbacks, and its composite diagram uses `ComposableArrows`.
-/

universe c ch e eh d dh f fh i v v'

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits SHIGURE.SemanticChanges

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]

/-- A finite path retains every intermediate model, witnessed rule, and
identification. The four model/witness universes are independent. -/
structure GeneralChangePath (F : E ⥤ ChangeGroupoid C) (n : ℕ) where
  /-- Models at every vertex, including both endpoints. -/
  vertex : Fin (n + 1) → ModelGroupoid C
  /-- Original one-step rules, including all their witnesses. -/
  edge : Fin n → E
  /-- Identification of the actual source of each rule. -/
  sourceIso (i : Fin n) : (vertex i.castSucc).of ≅ (F.obj (edge i)).of.left
  /-- Identification of the actual target of each rule. -/
  targetIso (i : Fin n) : (F.obj (edge i)).of.right ≅ (vertex i.succ).of

/-- Every comparison retains its vertex and rule components, with both
endpoint naturality equations. -/
@[ext] structure GeneralChangePathHom {F : E ⥤ ChangeGroupoid C} {n : ℕ}
    (x y : GeneralChangePath F n) where
  /-- Invertible comparison of every intermediate model. -/
  vertex (i : Fin (n + 1)) : x.vertex i ⟶ y.vertex i
  /-- Original invertible comparison of every witnessed rule. -/
  edge (i : Fin n) : x.edge i ⟶ y.edge i
  /-- Source comparison square. -/
  source_comm (i : Fin n) :
    (vertex i.castSucc).iso.hom ≫ (y.sourceIso i).hom =
      (x.sourceIso i).hom ≫ (F.map (edge i)).iso.hom.left
  /-- Target comparison square. -/
  target_comm (i : Fin n) :
    (F.map (edge i)).iso.hom.right ≫ (y.targetIso i).hom =
      (x.targetIso i).hom ≫ (vertex i.succ).iso.hom

/-- Turning both vertical isomorphisms around reverses their commuting square. -/
private theorem inv_square {X X' Y Y' : C} (a : X ≅ X') (b : Y ≅ Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (square : a.hom ≫ g = f ≫ b.hom) :
    a.inv ≫ f = g ≫ b.inv := by
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc a.hom a.inv, Iso.hom_inv_id, Category.id_comp,
    ← Category.assoc a.hom g, square, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A path comparison uses the image of the inverse rule comparison. -/
private theorem map_rule_inverse (F : E ⥤ ChangeGroupoid C) {x y : E} (a : x ⟶ y) :
    F.map (Groupoid.inv a) = CoreHom.mk (F.map a).iso.symm := by
  change F.map (Groupoid.inv a) = Groupoid.inv (F.map a)
  simp only [Groupoid.inv_eq_inv, Functor.map_inv]

/-- Path comparisons form a groupoid, without requiring rule arrows to be invertible. -/
instance generalChangePathGroupoid (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    Groupoid (GeneralChangePath F n) where
  Hom := GeneralChangePathHom
  id x :=
    { vertex := fun i => 𝟙 (x.vertex i)
      edge := fun i => 𝟙 (x.edge i)
      source_comm := by
        intro i
        rw [F.map_id]
        change 𝟙 _ ≫ (x.sourceIso i).hom = (x.sourceIso i).hom ≫ 𝟙 _
        simp
      target_comm := by
        intro i
        rw [F.map_id]
        change 𝟙 _ ≫ (x.targetIso i).hom = (x.targetIso i).hom ≫ 𝟙 _
        simp }
  comp a b :=
    { vertex := fun i => a.vertex i ≫ b.vertex i
      edge := fun i => a.edge i ≫ b.edge i
      source_comm := by
        intro i
        rw [F.map_comp]
        change ((a.vertex i.castSucc).iso.hom ≫ (b.vertex i.castSucc).iso.hom) ≫ _ =
          _ ≫ ((F.map (a.edge i)).iso.hom.left ≫ (F.map (b.edge i)).iso.hom.left)
        simp only [Category.assoc, b.source_comm i, reassoc_of% (a.source_comm i)]
      target_comm := by
        intro i
        rw [F.map_comp]
        change ((F.map (a.edge i)).iso.hom.right ≫ (F.map (b.edge i)).iso.hom.right) ≫ _ =
          _ ≫ ((a.vertex i.succ).iso.hom ≫ (b.vertex i.succ).iso.hom)
        simp only [Category.assoc, b.target_comm i, reassoc_of% (a.target_comm i)] }
  inv a :=
    { vertex := fun i => Groupoid.inv (a.vertex i)
      edge := fun i => Groupoid.inv (a.edge i)
      source_comm := by
        intro i
        rw [map_rule_inverse]
        exact inv_square (a.vertex i.castSucc).iso
          ((Arrow.leftFunc : Arrow C ⥤ C).mapIso (F.map (a.edge i)).iso) (a.source_comm i)
      target_comm := by
        intro i
        rw [map_rule_inverse]
        exact inv_square ((Arrow.rightFunc : Arrow C ⥤ C).mapIso (F.map (a.edge i)).iso)
          (a.vertex i.succ).iso (a.target_comm i) }
  id_comp := by
    intro x y a
    apply GeneralChangePathHom.ext
    · funext i; exact Category.id_comp (a.vertex i)
    · funext i; exact Category.id_comp (a.edge i)
  comp_id := by
    intro x y a
    apply GeneralChangePathHom.ext
    · funext i; exact Category.comp_id (a.vertex i)
    · funext i; exact Category.comp_id (a.edge i)
  assoc := by
    intro x y z t a b c
    apply GeneralChangePathHom.ext
    · funext i; exact Category.assoc (a.vertex i) (b.vertex i) (c.vertex i)
    · funext i; exact Category.assoc (a.edge i) (b.edge i) (c.edge i)
  inv_comp := by
    intro x y a
    apply GeneralChangePathHom.ext
    · funext i; exact Groupoid.inv_comp (a.vertex i)
    · funext i; exact Groupoid.inv_comp (a.edge i)
  comp_inv := by
    intro x y a
    apply GeneralChangePathHom.ext
    · funext i; exact Groupoid.comp_inv (a.vertex i)
    · funext i; exact Groupoid.comp_inv (a.edge i)

/-- The actual adjacent semantic arrow includes both endpoint identifications. -/
def GeneralChangePath.adjacent {F : E ⥤ ChangeGroupoid C} {n : ℕ}
    (x : GeneralChangePath F n) (i : Fin n) :
    (x.vertex i.castSucc).of ⟶ (x.vertex i.succ).of :=
  (x.sourceIso i).hom ≫ (F.obj (x.edge i)).of.hom ≫ (x.targetIso i).hom

/-- Each adjacent arrow is natural under the two endpoint squares and the rule square. -/
private theorem adjacent_naturality {F : E ⥤ ChangeGroupoid C} {n : ℕ}
    {x y : GeneralChangePath F n} (a : x ⟶ y) (i : Fin n) :
    x.adjacent i ≫ (a.vertex i.succ).iso.hom =
      (a.vertex i.castSucc).iso.hom ≫ y.adjacent i := by
  unfold GeneralChangePath.adjacent
  simp only [Category.assoc, reassoc_of% (a.source_comm i)]
  rw [Arrow.w_assoc ((F.map (a.edge i)).iso.hom), a.target_comm i]

/-- Use the endpoint identifications of §8.4 to turn a witnessed path into a composable chain for
evaluation by Theorem 7.7. -/
private noncomputable abbrev pathArrows {F : E ⥤ ChangeGroupoid C} {n : ℕ}
    (x : GeneralChangePath F n) : ComposableArrows C n :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => (x.vertex i).of) x.adjacent

/-- A path determines the genuine composable-arrow diagram of Theorem 7.7. -/
noncomputable def generalPathDiagram (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    GeneralChangePath F n ⥤ (Fin (n + 1) ⥤ C) where
  obj x := pathArrows x
  map {x y} a := ComposableArrows.homMk (F := pathArrows x) (G := pathArrows y)
    (fun i => (a.vertex i).iso.hom) (by
      intro i hi
      change (pathArrows x).map' i (i + 1) ≫ (a.vertex (⟨i, hi⟩ : Fin n).succ).iso.hom =
        (a.vertex (⟨i, hi⟩ : Fin n).castSucc).iso.hom ≫ (pathArrows y).map' i (i + 1)
      rw [ComposableArrows.mkOfObjOfMapSucc_map_succ (fun j => (x.vertex j).of) x.adjacent i hi,
        ComposableArrows.mkOfObjOfMapSucc_map_succ (fun j => (y.vertex j).of) y.adjacent i hi]
      exact adjacent_naturality a ⟨i, hi⟩)
  map_id x := NatTrans.ext (funext fun _ => rfl)
  map_comp a b := NatTrans.ext (funext fun _ => rfl)

/-- Taking the long arrow is an ordinary functor, so all comparison squares survive. -/
def diagramLongArrow (n : ℕ) : (Fin (n + 1) ⥤ C) ⥤ Arrow C where
  obj x := Arrow.mk (x.map (homOfLE (show (0 : Fin (n + 1)) ≤ Fin.last n by simp)))
  map a := Arrow.homMk (a.app 0) (a.app (Fin.last n)) (by
    exact (a.naturality _).symm)
  map_id x := Arrow.hom_ext _ _ rfl rfl
  map_comp a b := Arrow.hom_ext _ _ rfl rfl

/-- Main composite-change functor of §8.4, with arbitrary object and hom universes. -/
noncomputable def generalPathEvaluate (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    GeneralChangePath F n ⥤ ChangeGroupoid C :=
  Core.functorToCore (generalPathDiagram F n ⋙ diagramLongArrow n)

/-- Initial projection for §8.4. Taking vertex zero on paths and comparisons provides the model used
to impose starting conditions even at length zero. -/
def generalPathSource (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    GeneralChangePath F n ⥤ ModelGroupoid C where
  obj x := x.vertex 0
  map a := a.vertex 0
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- Final projection for §8.4. Taking the last vertex on paths and comparisons supplies the endpoint
to identify with the next path's initial model. -/
def generalPathTarget (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    GeneralChangePath F n ⥤ ModelGroupoid C where
  obj x := x.vertex (Fin.last n)
  map a := a.vertex (Fin.last n)
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- The finite-indexed representation has the specified evaluated endpoints. -/
theorem generalPathEvaluate_endpoints (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    generalPathEvaluate F n ⋙ source C = generalPathSource F n ∧
      generalPathEvaluate F n ⋙ target C = generalPathTarget F n := by
  constructor <;> refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  all_goals
    intro x y a
    apply Core.hom_ext
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    all_goals rfl

/-- An empty path has precisely its supplied model and no edge witnesses. -/
def generalEmptyPath (F : E ⥤ ChangeGroupoid C) (x : ModelGroupoid C) :
    GeneralChangePath F 0 where
  vertex _ := x
  edge := Fin.elim0
  sourceIso i := Fin.elim0 i
  targetIso i := Fin.elim0 i

/-- A map from the sole model of an empty path determines its entire comparison. -/
private def emptyPathTo (F : E ⥤ ChangeGroupoid C) (x : GeneralChangePath F 0) {y : ModelGroupoid C}
    (f : x.vertex 0 ⟶ y) : x ⟶ generalEmptyPath F y where
  vertex i := cast (congrArg (fun z => x.vertex z ⟶ y) (Subsingleton.elim (0 : Fin 1) i)) f
  edge i := i.elim0
  source_comm i := i.elim0
  target_comm i := i.elim0

/-- The single component also determines comparisons between any two empty paths. -/
private def emptyPathComparison {F : E ⥤ ChangeGroupoid C} (x y : GeneralChangePath F 0)
    (f : x.vertex 0 ⟶ y.vertex 0) : x ⟶ y where
  vertex i := cast (congrArg (fun j => x.vertex j ⟶ y.vertex j) (Subsingleton.elim (0 : Fin 1) i)) f
  edge i := i.elim0
  source_comm i := i.elim0
  target_comm i := i.elim0

/-- Simplification replaces the sole vertex component of the empty-path
comparison with its defining arrow. -/
@[simp] private theorem emptyPathTo_zero (F : E ⥤ ChangeGroupoid C) (x : GeneralChangePath F 0)
    {y : ModelGroupoid C} (f : x.vertex 0 ⟶ y) : (emptyPathTo F x f).vertex 0 = f := rfl

/-- Equality of comparisons between empty paths is detected at the sole vertex. -/
private theorem emptyPath_hom_ext {F : E ⥤ ChangeGroupoid C} {x y : GeneralChangePath F 0}
    {f g : x ⟶ y} (hf : f.vertex 0 = g.vertex 0) : f = g := by
  apply GeneralChangePathHom.ext
  · funext i
    exact (Subsingleton.elim (0 : Fin 1) i) ▸ hf
  · funext i
    exact i.elim0

/-- The constant empty path keeps every comparison of its sole model. -/
private def generalEmptyPaths (F : E ⥤ ChangeGroupoid C) : ModelGroupoid C ⥤ GeneralChangePath F 0 where
  obj := generalEmptyPath F
  map {x _} f := emptyPathTo F (generalEmptyPath F x) f
  map_id _ := emptyPath_hom_ext rfl
  map_comp _ _ := emptyPath_hom_ext rfl

/-- Empty paths recover precisely the whole model groupoid. -/
theorem generalPath_zero_equivalence (F : E ⥤ ChangeGroupoid C) :
    ∃ q : GeneralChangePath F 0 ≌ ModelGroupoid C,
      q.functor = generalPathSource F 0 := by
  refine ⟨{ functor := generalPathSource F 0
            inverse := generalEmptyPaths F
            unitIso := NatIso.ofComponents (fun x => asIso (emptyPathTo F x (𝟙 _))) ?_
            counitIso := Iso.refl _
            functor_unitIso_comp := ?_ }, rfl⟩
  · intro x y f
    apply emptyPath_hom_ext
    change f.vertex 0 ≫ 𝟙 _ = 𝟙 _ ≫ f.vertex 0
    simp
  · intro x
    change 𝟙 (x.vertex 0) ≫ 𝟙 _ = 𝟙 _
    simp

/-- Embed the first block of a path in §8.4, retaining its last vertex as the junction with the next
block. -/
private def firstPathVertex {n : ℕ} (m : ℕ) (i : Fin (n + 1)) : Fin (n + m + 1) :=
  ⟨i.val, by omega⟩

/-- Restrict a path to the first block, retaining the common vertex. -/
private def firstPathBlock (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    GeneralChangePath F (n + m) ⥤ GeneralChangePath F n where
  obj x := {
    vertex := fun i => x.vertex (firstPathVertex m i)
    edge := fun i => x.edge (Fin.castAdd m i)
    sourceIso := fun i => x.sourceIso (Fin.castAdd m i)
    targetIso := fun i => x.targetIso (Fin.castAdd m i) }
  map a := {
    vertex := fun i => a.vertex (firstPathVertex m i)
    edge := fun i => a.edge (Fin.castAdd m i)
    source_comm := fun i => a.source_comm (Fin.castAdd m i)
    target_comm := fun i => a.target_comm (Fin.castAdd m i) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restrict a path to the second block, starting at the same common vertex. -/
private def secondPathBlock (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    GeneralChangePath F (n + m) ⥤ GeneralChangePath F m where
  obj x := {
    vertex := fun i => x.vertex (Fin.natAdd n i)
    edge := fun i => x.edge (Fin.natAdd n i)
    sourceIso := fun i => x.sourceIso (Fin.natAdd n i)
    targetIso := fun i => x.targetIso (Fin.natAdd n i) }
  map a := {
    vertex := fun i => a.vertex (Fin.natAdd n i)
    edge := fun i => a.edge (Fin.natAdd n i)
    source_comm := fun i => a.source_comm (Fin.natAdd n i)
    target_comm := fun i => a.target_comm (Fin.natAdd n i) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Cut a witnessed path at the given length, using the shared vertex to supply the identity gluing
in the 2-pullback of §8.4. -/
private def splitPath (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    GeneralChangePath F (n + m) ⥤ CategoricalPullback (generalPathTarget F n) (generalPathSource F m) where
  obj x := ⟨(firstPathBlock F n m).obj x, (secondPathBlock F n m).obj x, Iso.refl _⟩
  map a := ⟨(firstPathBlock F n m).map a, (secondPathBlock F n m).map a, by
    let i : Fin (n + m + 1) := firstPathVertex m (Fin.last n)
    change a.vertex i ≫ 𝟙 _ = 𝟙 _ ≫ a.vertex i
    simp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Join dependent vertex data when the two readings of the shared vertex agree. -/
private def joinVertices {n m : ℕ} {V : Fin (n + m + 1) → Sort*}
    (l : ∀ i : Fin (n + 1), V (firstPathVertex m i))
    (r : ∀ i : Fin (m + 1), V (Fin.natAdd n i)) : ∀ i, V i :=
  Fin.addCases (m := n) (n := m + 1) (fun i => l i.castSucc) r

/-- Agreement at the junction recovers the entire left block of joined vertex data for the
comparison squares in §8.4. -/
private theorem joinVertices_left {n m : ℕ} {V : Fin (n + m + 1) → Sort*}
    (l : ∀ i : Fin (n + 1), V (firstPathVertex m i))
    (r : ∀ i : Fin (m + 1), V (Fin.natAdd n i)) (h : l (Fin.last n) = r 0) (i : Fin (n + 1)) :
    joinVertices l r (firstPathVertex m i) = l i := by
  induction i using Fin.lastCases with
  | last =>
    exact (Fin.addCases_right (m := n) (n := m + 1) (motive := V) (left := fun i : Fin n => l i.castSucc)
      (right := r) (0 : Fin (m + 1))).trans h.symm
  | cast i =>
    exact Fin.addCases_left (m := n) (n := m + 1) (motive := V) (left := fun j : Fin n => l j.castSucc) (right := r) i

/-- The right block supplies the junction, so its comparison squares in §8.4 can be checked before
matching the left vertex map. -/
private theorem joinVertices_right {n m : ℕ} {V : Fin (n + m + 1) → Sort*}
    (l : ∀ i : Fin (n + 1), V (firstPathVertex m i))
    (r : ∀ i : Fin (m + 1), V (Fin.natAdd n i)) (i : Fin (m + 1)) :
    joinVertices l r (Fin.natAdd n i) = r i :=
  Fin.addCases_right (m := n) (n := m + 1) (motive := V) (left := fun j : Fin n => l j.castSucc) (right := r) i

/-- Rule carriers and both endpoint isomorphisms at one edge. -/
private structure PathEdgeAt (F : E ⥤ ChangeGroupoid C) (X Y : ModelGroupoid C) where
  rule : E
  src : X.of ≅ (F.obj rule).of.left
  tgt : (F.obj rule).of.right ≅ Y.of

/-- Extract the rule and both endpoint identifications at a chosen step of §8.4 for transport during
concatenation. -/
private def edgeAt {F : E ⥤ ChangeGroupoid C} {n : ℕ} (x : GeneralChangePath F n) (i : Fin n) :
    PathEdgeAt F (x.vertex i.castSucc) (x.vertex i.succ) :=
  ⟨x.edge i, x.sourceIso i, x.targetIso i⟩

/-- Use the given vertex isomorphisms to adjust both endpoint identifications in §8.4 while
retaining the same rule witness. -/
private def PathEdgeAt.transport {F : E ⥤ ChangeGroupoid C} {X Y X' Y' : ModelGroupoid C}
    (e : PathEdgeAt F X' Y') (a : X ≅ X') (b : Y ≅ Y') : PathEdgeAt F X Y :=
  ⟨e.rule, a.hom.iso ≪≫ e.src, e.tgt ≪≫ b.hom.iso.symm⟩

/-- For fixed vertex maps, record the rule comparison and both commuting squares needed to assemble
a path comparison in §8.4. -/
private structure PathEdgeSquare {F : E ⥤ ChangeGroupoid C} {X Y X' Y' : ModelGroupoid C}
    (p : PathEdgeAt F X Y) (q : PathEdgeAt F X' Y') (a : X ⟶ X') (b : Y ⟶ Y') where
  rule : p.rule ⟶ q.rule
  src : a.iso.hom ≫ q.src.hom = p.src.hom ≫ (F.map rule).iso.hom.left
  tgt : (F.map rule).iso.hom.right ≫ q.tgt.hom = p.tgt.hom ≫ b.iso.hom

/-- When the first edge is the transport of the second, the identity rule comparison realizes the
required squares in §8.4. -/
private def PathEdgeSquare.ofTransport {F : E ⥤ ChangeGroupoid C} {X Y X' Y' : ModelGroupoid C}
    (p : PathEdgeAt F X Y) (q : PathEdgeAt F X' Y') (a : X ≅ X') (b : Y ≅ Y')
    (h : p = q.transport a b) : PathEdgeSquare p q a.hom b.hom := by
  subst p
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [F.map_id]
    change _ = (a.hom.iso.hom ≫ q.src.hom) ≫ 𝟙 _
    simp
  · rw [F.map_id]
    change 𝟙 _ ≫ q.tgt.hom = (q.tgt.hom ≫ b.hom.iso.inv) ≫ b.hom.iso.hom
    simp

/-- Assemble the concatenated path of §8.4 from a vertex list and witnessed edges already identified
with consecutive vertices. -/
private def pathOfEdges {F : E ⥤ ChangeGroupoid C} {n : ℕ} (V : Fin (n + 1) → ModelGroupoid C)
    (p : ∀ i : Fin n, PathEdgeAt F (V i.castSucc) (V i.succ)) : GeneralChangePath F n :=
  ⟨V, fun i => (p i).rule, fun i => (p i).src, fun i => (p i).tgt⟩

/-- Assemble a comparison in §8.4 from vertex maps using the supplied rule squares on adjacent
vertices. -/
private def pathOfSquares {F : E ⥤ ChangeGroupoid C} {n : ℕ} {x y : GeneralChangePath F n}
    (a : ∀ i, x.vertex i ⟶ y.vertex i)
    (p : ∀ i, PathEdgeSquare (edgeAt x i) (edgeAt y i) (a i.castSucc) (a i.succ)) : x ⟶ y :=
  ⟨a, fun i => (p i).rule, fun i => (p i).src, fun i => (p i).tgt⟩

/-- Use the pullback square to match the vertex maps at the cut and lift a pair of block comparisons
to the full path in §8.4. -/
private def joinPathComparison {F : E ⥤ ChangeGroupoid C} {n m : ℕ} {x y : GeneralChangePath F (n + m)}
    (f : (splitPath F n m).obj x ⟶ (splitPath F n m).obj y) : x ⟶ y := by
  let l (i : Fin (n + 1)) := f.fst.vertex i
  let r (i : Fin (m + 1)) := f.snd.vertex i
  have glue : l (Fin.last n) = r 0 := by
    have w := f.w
    change l (Fin.last n) ≫ 𝟙 _ = 𝟙 _ ≫ r 0 at w
    simpa only [Category.comp_id, Category.id_comp] using w
  let v := joinVertices (n := n) (m := m) (V := fun i => x.vertex i ⟶ y.vertex i) l r
  let e : (j : Fin (n + m)) → x.edge j ⟶ y.edge j := Fin.addCases f.fst.edge f.snd.edge
  have el (i : Fin n) : e (Fin.castAdd m i) = f.fst.edge i := Fin.addCases_left i
  have er (i : Fin m) : e (Fin.natAdd n i) = f.snd.edge i := Fin.addCases_right i
  refine ⟨v, e, ?_, ?_⟩
  · refine Fin.addCases (m := n) (n := m) (fun i => ?_) (fun i => ?_)
    · change (v (firstPathVertex m i.castSucc)).iso.hom ≫ _ = _ ≫ (F.map (e (Fin.castAdd m i))).iso.hom.left
      rw [show v (firstPathVertex m i.castSucc) = l i.castSucc from
        joinVertices_left (V := fun j => x.vertex j ⟶ y.vertex j) l r glue i.castSucc, el i]
      exact f.fst.source_comm i
    · change (v (Fin.natAdd n i.castSucc)).iso.hom ≫ _ = _ ≫ (F.map (e (Fin.natAdd n i))).iso.hom.left
      rw [show v (Fin.natAdd n i.castSucc) = r i.castSucc from
        joinVertices_right (V := fun j => x.vertex j ⟶ y.vertex j) l r i.castSucc, er i]
      exact f.snd.source_comm i
  · refine Fin.addCases (m := n) (n := m) (fun i => ?_) (fun i => ?_)
    · change (F.map (e (Fin.castAdd m i))).iso.hom.right ≫ _ = _ ≫ (v (firstPathVertex m i.succ)).iso.hom
      rw [show v (firstPathVertex m i.succ) = l i.succ from
        joinVertices_left (V := fun j => x.vertex j ⟶ y.vertex j) l r glue i.succ, el i]
      exact f.fst.target_comm i
    · change (F.map (e (Fin.natAdd n i))).iso.hom.right ≫ _ = _ ≫ (v (Fin.natAdd n i.succ)).iso.hom
      rw [show v (Fin.natAdd n i.succ) = r i.succ from
        joinVertices_right (V := fun j => x.vertex j ⟶ y.vertex j) l r i.succ, er i]
      exact f.snd.target_comm i

/-- Verify fullness of the split functor in §8.4 by recovering both components of a compatible
comparison after joining. -/
private theorem splitPath_full {F : E ⥤ ChangeGroupoid C} {n m : ℕ} {x y : GeneralChangePath F (n + m)}
    (f : (splitPath F n m).obj x ⟶ (splitPath F n m).obj y) :
    (splitPath F n m).map (joinPathComparison f) = f := by
  have glue : f.fst.vertex (Fin.last n) = f.snd.vertex 0 := by
    have w := f.w
    change f.fst.vertex (Fin.last n) ≫ 𝟙 _ = 𝟙 _ ≫ f.snd.vertex 0 at w
    simpa only [Category.comp_id, Category.id_comp] using w
  apply CategoricalPullback.hom_ext
  · apply GeneralChangePathHom.ext
    · funext i; exact joinVertices_left (V := fun j => x.vertex j ⟶ y.vertex j) f.fst.vertex f.snd.vertex glue i
    · funext i
      exact Fin.addCases_left (motive := fun j => x.edge j ⟶ y.edge j)
        (left := f.fst.edge) (right := f.snd.edge) i
  · apply GeneralChangePathHom.ext
    · funext i; exact joinVertices_right (V := fun j => x.vertex j ⟶ y.vertex j) f.fst.vertex f.snd.vertex i
    · funext i
      exact Fin.addCases_right (motive := fun j => x.edge j ⟶ y.edge j)
        (left := f.fst.edge) (right := f.snd.edge) i

/-- Equality on both blocks determines every vertex and rule map, giving faithfulness of the split
functor in §8.4. -/
private theorem splitPath_faithful {F : E ⥤ ChangeGroupoid C} {n m : ℕ} {x y : GeneralChangePath F (n + m)}
    (f g : x ⟶ y) (h : (splitPath F n m).map f = (splitPath F n m).map g) : f = g := by
  apply GeneralChangePathHom.ext
  · funext i
    exact Fin.addCases (m := n) (n := m + 1) (fun j => congrArg (fun t : (splitPath F n m).obj x ⟶ (splitPath F n m).obj y => t.fst.vertex j.castSucc) h)
      (fun j => congrArg (fun t : (splitPath F n m).obj x ⟶ (splitPath F n m).obj y => t.snd.vertex j) h) i
  · funext i
    exact Fin.addCases (m := n) (n := m) (fun j => congrArg (fun t : (splitPath F n m).obj x ⟶ (splitPath F n m).obj y => t.fst.edge j) h)
      (fun j => congrArg (fun t : (splitPath F n m).obj x ⟶ (splitPath F n m).obj y => t.snd.edge j) h) i

/-- Transport the edges along the given gluing isomorphism to realize any pair of paths in §8.4 up
to comparison. -/
private theorem splitPath_surjective {F : E ⥤ ChangeGroupoid C} {n m : ℕ}
    (x : CategoricalPullback (generalPathTarget F n) (generalPathSource F m)) :
    ∃ p, Nonempty ((splitPath F n m).obj p ≅ x) := by
  let V : Fin (n + m + 1) → ModelGroupoid C :=
    Fin.addCases (m := n) (n := m + 1) (fun i => x.fst.vertex i.castSucc) x.snd.vertex
  let r (i : Fin (m + 1)) : V (Fin.natAdd n i) ≅ x.snd.vertex i := eqToIso (Fin.addCases_right i)
  let l : (i : Fin (n + 1)) → V (firstPathVertex m i) ≅ x.fst.vertex i :=
    Fin.lastCases (r 0 ≪≫ x.iso.symm) (fun i => eqToIso (Fin.addCases_left i))
  let left (i : Fin n) := (edgeAt x.fst i).transport (l i.castSucc) (l i.succ)
  let right (i : Fin m) := (edgeAt x.snd i).transport (r i.castSucc) (r i.succ)
  let edges : (i : Fin (n + m)) → PathEdgeAt F (V i.castSucc) (V i.succ) := Fin.addCases left right
  let p := pathOfEdges V edges
  let a : (firstPathBlock F n m).obj p ⟶ x.fst :=
    pathOfSquares (fun i => (l i).hom) (fun i => PathEdgeSquare.ofTransport (edges (Fin.castAdd m i))
      (edgeAt x.fst i) (l i.castSucc) (l i.succ) (Fin.addCases_left i))
  let b : (secondPathBlock F n m).obj p ⟶ x.snd :=
    pathOfSquares (fun i => (r i).hom) (fun i => PathEdgeSquare.ofTransport (edges (Fin.natAdd n i))
      (edgeAt x.snd i) (r i.castSucc) (r i.succ) (Fin.addCases_right i))
  refine ⟨p, ⟨asIso (show (splitPath F n m).obj p ⟶ x from ⟨a, b, ?_⟩)⟩⟩
  change (l (Fin.last n)).hom ≫ x.iso.hom = 𝟙 _ ≫ (r 0).hom
  simp [l]

/-- Combine comparison lifting, uniqueness and essential surjectivity to identify witnessed paths
with the two-block pullback of §8.4. -/
private def splitPathEquivalence (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    GeneralChangePath F (n + m) ≌ CategoricalPullback (generalPathTarget F n) (generalPathSource F m) := by
  letI : (splitPath F n m).IsEquivalence :=
    { faithful := ⟨fun {x y} {f g} h => splitPath_faithful f g h⟩
      full := ⟨fun f => ⟨joinPathComparison f, splitPath_full f⟩⟩
      essSurj := ⟨fun x => splitPath_surjective x⟩ }
  exact (splitPath F n m).asEquivalence

/-- Project a length-one path in §8.4 to its witnessed rule for the inductive description of the
path groupoid. -/
private def onePathEdge (F : E ⥤ ChangeGroupoid C) : GeneralChangePath F 1 ⥤ E where
  obj x := x.edge 0
  map f := f.edge 0
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Conjugate the endpoints of a rule comparison by the supplied identifications to lift it to
length-one paths in §8.4. -/
private def onePathLift {F : E ⥤ ChangeGroupoid C} {x y : GeneralChangePath F 1}
    (f : x.edge 0 ⟶ y.edge 0) : x ⟶ y where
  vertex := Fin.cons
    ⟨x.sourceIso 0 ≪≫ ((F ⋙ source C).map f).iso ≪≫ (y.sourceIso 0).symm⟩
    (Fin.cons ⟨(x.targetIso 0).symm ≪≫ ((F ⋙ target C).map f).iso ≪≫ y.targetIso 0⟩ (fun i => i.elim0))
  edge := Fin.cons f (fun i => i.elim0)
  source_comm i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (((x.sourceIso 0).hom ≫ (F.map f).iso.hom.left ≫ (y.sourceIso 0).inv) ≫ (y.sourceIso 0).hom) = _
    simp
  target_comm i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change _ = (x.targetIso 0).hom ≫ (x.targetIso 0).inv ≫ (F.map f).iso.hom.right ≫ (y.targetIso 0).hom
    simp

/-- The two commuting endpoint squares recover a length-one comparison from its rule map, proving
faithfulness in §8.4. -/
private theorem onePathLift_map {F : E ⥤ ChangeGroupoid C} {x y : GeneralChangePath F 1}
    (f : x ⟶ y) : onePathLift (f.edge 0) = f := by
  apply GeneralChangePathHom.ext
  · funext i
    apply Core.hom_ext
    induction i using Fin.cases with
    | zero =>
      change (x.sourceIso 0).hom ≫ (F.map (f.edge 0)).iso.hom.left ≫ (y.sourceIso 0).inv = _
      have h := f.source_comm (0 : Fin 1)
      change (f.vertex (0 : Fin 2)).iso.hom ≫ (y.sourceIso 0).hom =
        (x.sourceIso 0).hom ≫ (F.map (f.edge 0)).iso.hom.left at h
      rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    | succ i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change (x.targetIso 0).inv ≫ (F.map (f.edge 0)).iso.hom.right ≫ (y.targetIso 0).hom = _
      rw [f.target_comm 0, Iso.inv_hom_id_assoc]
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- Use the actual source and target of a given rule to show every witness occurs in a length-one
path in §8.4. -/
private def singleWitnessPath (F : E ⥤ ChangeGroupoid C) (e : E) : GeneralChangePath F 1 where
  vertex := Fin.cons ((F ⋙ source C).obj e) (fun _ => (F ⋙ target C).obj e)
  edge _ := e
  sourceIso i := by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Iso.refl _
  targetIso i := by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Iso.refl _

/-- Use the unique lift of rule comparisons and the path on each rule to replace the length-one
factor in §8.4. -/
private instance onePathEdge_isEquivalence (F : E ⥤ ChangeGroupoid C) : (onePathEdge F).IsEquivalence where
  faithful := ⟨fun {x y} {f g} h =>
    (onePathLift_map f).symm.trans ((congrArg (onePathLift (x := x) (y := y)) h).trans (onePathLift_map g))⟩
  full := ⟨fun f => ⟨onePathLift f, rfl⟩⟩
  essSurj := ⟨fun e => ⟨singleWitnessPath F e, ⟨Iso.refl _⟩⟩⟩

/-- Use the source identification and its comparison square to preserve the junction when replacing
a one-step path in §8.4. -/
private def onePathSourceIso (F : E ⥤ ChangeGroupoid C) :
    onePathEdge F ⋙ (F ⋙ source C) ≅ generalPathSource F 1 :=
  (NatIso.ofComponents (fun x => Core.isoMk (x.sourceIso 0)) (by
    intro x y f
    exact Core.hom_ext (f.source_comm 0))).symm

/-- Invert the gluing isomorphism of a categorical pullback to put the one-step factor of §8.4 on
the left. -/
private def swapPathLegs {A B M : Type*} [Category* A] [Category* B] [Category* M]
    (L : A ⥤ M) (R : B ⥤ M) : CategoricalPullback L R ⥤ CategoricalPullback R L where
  obj x := ⟨x.snd, x.fst, x.iso.symm⟩
  map f := ⟨f.snd, f.fst, f.w'⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Swapping twice restores each gluing isomorphism, allowing the equivalence on the left factor to
act on the right in §8.4. -/
private def swapPathLegsEquiv {A B M : Type*} [Category* A] [Category* B] [Category* M]
    (L : A ⥤ M) (R : B ⥤ M) : CategoricalPullback L R ≌ CategoricalPullback R L where
  functor := swapPathLegs L R
  inverse := swapPathLegs R L
  unitIso := NatIso.ofComponents (fun x => Iso.refl x) (by intro x y f; change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp)
  counitIso := NatIso.ofComponents (fun x => Iso.refl x) (by intro x y f; change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp)

/-- Transport the left leg of a two-fiber product along an equivalence.
The object retains its right factor and the given natural comparison acts on the glue. -/
private theorem pullbackLeft_isEquivalence {A A' B M : Type*}
    [Category* A] [Category* A'] [Category* B] [Category* M]
    {L : A ⥤ A'} [L.IsEquivalence] {G : A' ⥤ M} {F : A ⥤ M} {H : B ⥤ M}
    (ν : L ⋙ G ≅ F) :
    (pullbackMap (F := F) (G := H) (F' := G) (G' := H)
      L (𝟭 M) (𝟭 B) ν (Iso.refl _)).IsEquivalence := by
  let Q : CategoricalPullback F H ⥤ CategoricalPullback G H :=
    pullbackMap L (𝟭 M) (𝟭 B) ν (Iso.refl _)
  have glue (x : CategoricalPullback F H) : (Q.obj x).iso.hom = (ν.app x.fst).hom ≫ x.iso.hom := by
    simp [Q, pullbackMap]
  change Q.IsEquivalence
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro x y f g eq
    apply CategoricalPullback.hom_ext
    · exact L.map_injective (congrArg (fun h : Q.obj x ⟶ Q.obj y => h.fst) eq)
    · exact congrArg (fun h : Q.obj x ⟶ Q.obj y => h.snd) eq
  · intro x y f
    refine ⟨⟨L.preimage f.fst, f.snd, ?_⟩, CategoricalPullback.hom_ext (L.map_preimage _) rfl⟩
    have square := f.w
    rw [glue x, glue y] at square
    have natural := ν.hom.naturality (L.preimage f.fst)
    change G.map (L.map (L.preimage f.fst)) ≫ (ν.app y.fst).hom =
      (ν.app x.fst).hom ≫ F.map (L.preimage f.fst) at natural
    rw [L.map_preimage] at natural
    apply (cancel_epi (ν.app x.fst).hom).mp
    rw [← Category.assoc, ← natural, Category.assoc, square, Category.assoc]
  · intro y
    let p := L.objPreimage y.fst
    let a := L.objObjPreimageIso y.fst
    let x : CategoricalPullback F H := ⟨p, y.snd, (ν.app p).symm ≪≫ G.mapIso a ≪≫ y.iso⟩
    refine ⟨x, ⟨CategoricalPullback.mkIso a (Iso.refl _) ?_⟩⟩
    rw [glue]
    change G.map a.hom ≫ y.iso.hom =
      ((ν.app p).hom ≫ (ν.app p).inv ≫ G.map a.hom ≫ y.iso.hom) ≫ H.map (𝟙 _)
    simp

/-- One-edge paths recover every original rule and every original comparison. -/
theorem generalPath_one_equivalence (F : E ⥤ ChangeGroupoid C) :
    ∃ q : GeneralChangePath F 1 ≌ E,
      ∀ x, q.functor.obj x = x.edge 0 := by
  exact ⟨(onePathEdge F).asEquivalence, fun _ => rfl⟩

/-- The recursive two-fiber product characterization uses the full endpoint
identifications, without any universe alignment premise. -/
theorem generalPath_step_equivalence (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    Nonempty (GeneralChangePath F (n + 1) ≌
      CategoricalPullback (generalPathTarget F n) (F ⋙ source C)) := by
  let P := generalPathTarget F n
  let S := generalPathSource F 1
  let H := F ⋙ source C
  let L : CategoricalPullback S P ⥤ CategoricalPullback H P :=
    pullbackMap (onePathEdge F) (𝟭 _) (𝟭 _) (onePathSourceIso F) (Iso.refl _)
  letI : L.IsEquivalence := pullbackLeft_isEquivalence (onePathSourceIso F)
  exact ⟨(splitPathEquivalence F n 1).trans
    ((swapPathLegsEquiv P S).trans (L.asEquivalence.trans (swapPathLegsEquiv H P)))⟩

/-- Two paths concatenate only over a specified endpoint isomorphism. -/
abbrev GeneralPathJoin (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :=
  CategoricalPullback (generalPathTarget F n) (generalPathSource F m)

/-- Actual concatenation data retains both paths and their specified gluing. -/
def generalConcat (F : E ⥤ ChangeGroupoid C) {n m : ℕ}
    (x : GeneralChangePath F n) (y : GeneralChangePath F m)
    (α : (generalPathTarget F n).obj x ≅ (generalPathSource F m).obj y) :
    GeneralPathJoin F n m := ⟨x, y, α⟩

/-- Paste two semantic squares along the specified, natural middle identification. -/
private theorem paste_arrow_squares {p p' q q' : Arrow C}
    (a : p ⟶ p') (b : q ⟶ q') {glue : p.right ⟶ q.left} {glue' : p'.right ⟶ q'.left}
    (w : a.right ≫ glue' = glue ≫ b.left) :
    a.left ≫ (p'.hom ≫ glue' ≫ q'.hom) = (p.hom ≫ glue ≫ q.hom) ≫ b.right := by
  simp only [Category.assoc]
  rw [Arrow.w_assoc a, ← Category.assoc a.right, w, Category.assoc, Arrow.w b]

/-- The evaluated concatenation inserts its given endpoint identification. -/
noncomputable def generalJoinEvaluate (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    GeneralPathJoin F n m ⥤ ChangeGroupoid C :=
  Core.functorToCore
    { obj := fun x => Arrow.mk
        (((generalPathEvaluate F n).obj x.fst).of.hom ≫ x.iso.hom.iso.hom ≫
          ((generalPathEvaluate F m).obj x.snd).of.hom)
      map := fun {x y} a =>
        let p := ((generalPathEvaluate F n).map a.fst).iso.hom
        let q := ((generalPathEvaluate F m).map a.snd).iso.hom
        have middle : p.right ≫ y.iso.hom.iso.hom = x.iso.hom.iso.hom ≫ q.left :=
          congrArg (fun f => (CoreHom.iso f).hom) a.w
        Arrow.homMk p.left q.right
          (paste_arrow_squares p q (glue := x.iso.hom.iso.hom) (glue' := y.iso.hom.iso.hom) middle)
      map_id := by intro; apply Arrow.hom_ext <;> simp
      map_comp := by intros; apply Arrow.hom_ext <;> simp }

/-- The interval endpoints are expressed directly as vertices of the given path. -/
private def pathInterval {F : E ⥤ ChangeGroupoid C} {n : ℕ} (x : GeneralChangePath F n)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    (x.vertex ⟨a, by omega⟩).of ⟶ (x.vertex ⟨b, by omega⟩).of := by
  exact (pathArrows x).map' a b hab hb

/-- At any valid vertex the nerve identity of Theorem 7.7 starts the induction on the length of a
path block in §8.4. -/
private theorem pathInterval_self {F : E ⥤ ChangeGroupoid C} {n : ℕ} (x : GeneralChangePath F n)
    (a : ℕ) (ha : a ≤ n) : pathInterval x a a le_rfl ha = 𝟙 _ := by
  exact (pathArrows x).map'_self a ha

/-- For a valid edge index, read the successor interval as its identified edge in the block
induction of §8.4. -/
private theorem pathInterval_succ {F : E ⥤ ChangeGroupoid C} {n : ℕ} (x : GeneralChangePath F n)
    (a : ℕ) (ha : a < n) : pathInterval x a (a + 1) (by omega) ha = x.adjacent ⟨a, ha⟩ := by
  exact ComposableArrows.mkOfObjOfMapSucc_map_succ (fun i => (x.vertex i).of) x.adjacent a ha

/-- Use functoriality in Theorem 7.7 at three ordered path positions to split interval evaluation in
§8.4. -/
private theorem pathInterval_comp {F : E ⥤ ChangeGroupoid C} {n : ℕ} (x : GeneralChangePath F n)
    (a b d : ℕ) (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ n) :
    pathInterval x a d (hab.trans hbd) hd = pathInterval x a b hab (hbd.trans hd) ≫
      pathInterval x b d hbd hd := by
  exact (pathArrows x).map'_comp a b d hab hbd hd

/-- The map along any initial interval of the composable diagram is unchanged in the first block. -/
private theorem firstBlockMap {F : E ⥤ ChangeGroupoid C} {n m : ℕ} (x : GeneralChangePath F (n + m))
    (j : ℕ) (hj : j ≤ n) :
    pathInterval ((firstPathBlock F n m).obj x) 0 j (Nat.zero_le _) hj =
      pathInterval x 0 j (Nat.zero_le _) (by omega) := by
  let y := (firstPathBlock F n m).obj x
  induction j with
  | zero => exact (pathInterval_self y 0 (by omega)).trans (pathInterval_self x 0 (by omega)).symm
  | succ j ih =>
    have h : j < n := by omega
    have e : pathInterval y j (j + 1) (by omega) (by omega) =
        pathInterval x j (j + 1) (by omega) (by omega) :=
      (pathInterval_succ y j h).trans (pathInterval_succ x j (by omega)).symm
    exact (pathInterval_comp y 0 j (j + 1) (by omega) (by omega) (by omega)).trans
      ((congrArg₂ (· ≫ ·) (ih (by omega)) e).trans
        (pathInterval_comp x 0 j (j + 1) (by omega) (by omega) (by omega)).symm)

/-- The second block reads the interval beginning at the common vertex. -/
private theorem secondBlockMap {F : E ⥤ ChangeGroupoid C} {n m : ℕ} (x : GeneralChangePath F (n + m))
    (j : ℕ) (hj : j ≤ m) :
    pathInterval ((secondPathBlock F n m).obj x) 0 j (Nat.zero_le _) hj =
      pathInterval x n (n + j) (by omega) (by omega) := by
  let y := (secondPathBlock F n m).obj x
  induction j with
  | zero => exact (pathInterval_self y 0 (by omega)).trans (pathInterval_self x n (by omega)).symm
  | succ j ih =>
    have h : j < m := by omega
    have e : pathInterval y j (j + 1) (by omega) (by omega) =
        pathInterval x (n + j) (n + j + 1) (by omega) (by omega) :=
      (pathInterval_succ y j h).trans (pathInterval_succ x (n + j) (by omega)).symm
    exact (pathInterval_comp y 0 j (j + 1) (by omega) (by omega) (by omega)).trans
      ((congrArg₂ (· ≫ ·) (ih (by omega)) e).trans
        (pathInterval_comp x n (n + j) (n + j + 1) (by omega) (by omega) (by omega)).symm)

/-- Use interval composition at the shared vertex to compare whole-path evaluation with evaluation
after splitting in §8.4. -/
private def splitEvaluation (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    generalPathEvaluate F (n + m) ≅ splitPath F n m ⋙ generalJoinEvaluate F n m := by
  refine NatIso.ofComponents (fun x => Core.isoMk (Arrow.isoMk (Iso.refl _) (Iso.refl _) ?_)) ?_
  · let X := pathArrows x
    let L := pathArrows ((firstPathBlock F n m).obj x)
    let R := pathArrows ((secondPathBlock F n m).obj x)
    change 𝟙 _ ≫ (L.map' 0 n ≫ 𝟙 _ ≫ R.map' 0 m) = X.map' 0 (n + m) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact (congrArg₂ (· ≫ ·) (firstBlockMap (n := n) (m := m) x n le_rfl)
      (secondBlockMap (n := n) (m := m) x m le_rfl)).trans
      (pathInterval_comp x 0 n (n + m) (by omega) (by omega) (by omega)).symm
  · intro x y f
    apply Core.hom_ext
    apply Arrow.hom_ext
    · change (f.vertex 0).iso.hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.vertex 0).iso.hom
      simp
    · change (f.vertex (Fin.last (n + m))).iso.hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.vertex (Fin.last (n + m))).iso.hom
      simp

/-- Recover a comparison on the inverse equivalence from its comparison after splitting. -/
private def unsplitIso {A B M : Type*} [Category* A] [Category* B] [Category* M]
    (q : A ≌ B) {G : A ⥤ M} {H : B ⥤ M} (α : G ≅ q.functor ⋙ H) : q.inverse ⋙ G ≅ H :=
  isoWhiskerLeft q.inverse α ≪≫ (Functor.associator q.inverse q.functor H).symm ≪≫
    isoWhiskerRight q.counitIso H ≪≫ Functor.leftUnitor H

/-- Concatenation has the standard length-addition representation and the same
composite arrow, on all objects and all comparisons. -/
theorem generalPath_concat_equivalence (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    ∃ q : GeneralPathJoin F n m ≌ GeneralChangePath F (n + m),
      Nonempty (q.functor ⋙ generalPathEvaluate F (n + m) ≅ generalJoinEvaluate F n m) := by
  exact ⟨(splitPathEquivalence F n m).symm, ⟨unsplitIso (splitPathEquivalence F n m) (splitEvaluation F n m)⟩⟩

/-- Empty-path evaluation is the identity semantic arrow. -/
theorem generalPathEvaluate_zero (F : E ⥤ ChangeGroupoid C) (x : GeneralChangePath F 0) :
    ((generalPathEvaluate F 0).obj x).of.hom = 𝟙 (x.vertex 0).of := by
  change ((generalPathDiagram F 0).obj x).map (𝟙 (0 : Fin 1)) = _
  exact CategoryTheory.Functor.map_id _ _

/-- A left empty path is removed using its actual gluing comparison. -/
private def generalLeftUnitor (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    GeneralPathJoin F 0 n ≌ GeneralChangePath F n where
  functor := CategoricalPullback.π₂ _ _
  inverse :=
    { obj := fun x => ⟨generalEmptyPath F (x.vertex 0), x, Iso.refl _⟩
      map := fun f => ⟨(generalEmptyPaths F).map (f.vertex 0), f, by
        change f.vertex 0 ≫ 𝟙 _ = 𝟙 _ ≫ f.vertex 0
        simp⟩
      map_id := by intro; exact CategoricalPullback.hom_ext (by exact (generalEmptyPaths F).map_id _) rfl
      map_comp := by intros; exact CategoricalPullback.hom_ext (by exact (generalEmptyPaths F).map_comp _ _) rfl }
  unitIso := NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (asIso (emptyPathTo F x.fst x.iso.hom)) (Iso.refl _) (by
      change x.iso.hom ≫ 𝟙 _ = x.iso.hom ≫ 𝟙 _
      rfl)) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · apply emptyPath_hom_ext
        exact f.w
      · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp)
  counitIso := Iso.refl _
  functor_unitIso_comp := by intro x; change 𝟙 x.snd ≫ 𝟙 _ = 𝟙 _; simp

/-- A right empty path is removed using its actual inverse gluing comparison. -/
private def generalRightUnitor (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    GeneralPathJoin F n 0 ≌ GeneralChangePath F n where
  functor := CategoricalPullback.π₁ _ _
  inverse :=
    { obj := fun x => ⟨x, generalEmptyPath F (x.vertex (Fin.last n)), Iso.refl _⟩
      map := fun f => ⟨f, (generalEmptyPaths F).map (f.vertex (Fin.last n)), by
        change f.vertex (Fin.last n) ≫ 𝟙 _ = 𝟙 _ ≫ f.vertex (Fin.last n)
        simp⟩
      map_id := by intro; exact CategoricalPullback.hom_ext rfl (by exact (generalEmptyPaths F).map_id _)
      map_comp := by intros; exact CategoricalPullback.hom_ext rfl (by exact (generalEmptyPaths F).map_comp _ _) }
  unitIso := NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Iso.refl _) (asIso (emptyPathTo F x.snd x.iso.inv)) (by
      change 𝟙 _ ≫ 𝟙 _ = x.iso.hom ≫ x.iso.inv
      simp)) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · change f.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst
        simp
      · apply emptyPath_hom_ext
        exact f.w')
  counitIso := Iso.refl _
  functor_unitIso_comp := by intro x; change 𝟙 x.fst ≫ 𝟙 _ = 𝟙 _; simp

/-- The left unitor's comparison uses the supplied left gluing isomorphism. -/
private def generalLeftUnitEvaluation (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    (generalLeftUnitor F n).functor ⋙ generalPathEvaluate F n ≅ generalJoinEvaluate F 0 n := by
  refine (NatIso.ofComponents (fun x => ?_) ?_).symm
  · refine Core.isoMk (Arrow.isoMk x.iso.hom.iso (Iso.refl _) ?_)
    change x.iso.hom.iso.hom ≫ ((generalPathEvaluate F n).obj x.snd).of.hom =
      (((generalPathEvaluate F 0).obj x.fst).of.hom ≫ x.iso.hom.iso.hom ≫
        ((generalPathEvaluate F n).obj x.snd).of.hom) ≫ 𝟙 _
    simp only [generalPathEvaluate_zero, Category.comp_id]
    exact (Category.id_comp
      (x.iso.hom.iso.hom ≫ ((generalPathEvaluate F n).obj x.snd).of.hom)).symm
  · intro x y f
    apply Core.hom_ext
    apply Arrow.hom_ext
    · exact congrArg (fun p => (CoreHom.iso p).hom) f.w
    · change ((generalPathEvaluate F n).map f.snd).iso.hom.right ≫ 𝟙 _ =
        𝟙 _ ≫ ((generalPathEvaluate F n).map f.snd).iso.hom.right
      simp

/-- The right unitor's comparison uses the inverse of the supplied right gluing isomorphism. -/
private def generalRightUnitEvaluation (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    (generalRightUnitor F n).functor ⋙ generalPathEvaluate F n ≅ generalJoinEvaluate F n 0 := by
  refine (NatIso.ofComponents (fun x => ?_) ?_).symm
  · refine Core.isoMk (Arrow.isoMk (Iso.refl _) x.iso.inv.iso ?_)
    change 𝟙 _ ≫ ((generalPathEvaluate F n).obj x.fst).of.hom =
      (((generalPathEvaluate F n).obj x.fst).of.hom ≫ x.iso.hom.iso.hom ≫
        ((generalPathEvaluate F 0).obj x.snd).of.hom) ≫ x.iso.inv.iso.hom
    have h : x.iso.hom.iso.hom ≫ x.iso.inv.iso.hom = 𝟙 _ :=
      congrArg (fun g => (CoreHom.iso g).hom) x.iso.hom_inv_id
    simp only [generalPathEvaluate_zero, Category.id_comp, Category.assoc]
    let p := ((generalPathEvaluate F n).obj x.fst).of.hom
    let a := x.iso.hom.iso.hom
    let b := x.iso.inv.iso.hom
    calc
      p = p ≫ 𝟙 _ := (Category.comp_id p).symm
      _ = p ≫ a ≫ b := congrArg (fun q => p ≫ q) h.symm
      _ = p ≫ a ≫ 𝟙 _ ≫ b :=
        congrArg (fun q => p ≫ a ≫ q) (Category.id_comp b).symm
  · intro x y f
    apply Core.hom_ext
    apply Arrow.hom_ext
    · change ((generalPathEvaluate F n).map f.fst).iso.hom.left ≫ 𝟙 _ =
        𝟙 _ ≫ ((generalPathEvaluate F n).map f.fst).iso.hom.left
      simp
    · exact congrArg (fun p => (CoreHom.iso p).hom) f.w'

/-- General left unit, on all paths and all comparisons and with compatible evaluation. -/
theorem generalPath_left_unit (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    ∃ q : GeneralPathJoin F 0 n ≌ GeneralChangePath F n,
      Nonempty (q.functor ⋙ generalPathEvaluate F n ≅ generalJoinEvaluate F 0 n) :=
  ⟨generalLeftUnitor F n, ⟨generalLeftUnitEvaluation F n⟩⟩

/-- General right unit, on all paths and all comparisons and with compatible evaluation. -/
theorem generalPath_right_unit (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    ∃ q : GeneralPathJoin F n 0 ≌ GeneralChangePath F n,
      Nonempty (q.functor ⋙ generalPathEvaluate F n ≅ generalJoinEvaluate F n 0) :=
  ⟨generalRightUnitor F n, ⟨generalRightUnitEvaluation F n⟩⟩

/-- Left-associated composable triples, before any normalization of lengths. -/
abbrev GeneralPathTripleLeft (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) :=
  CategoricalPullback
    (CategoricalPullback.π₂ (generalPathTarget F n) (generalPathSource F m) ⋙ generalPathTarget F m)
    (generalPathSource F l)

/-- Right-associated composable triples, retaining the same two gluing isomorphisms. -/
abbrev GeneralPathTripleRight (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) :=
  CategoricalPullback (generalPathTarget F n)
    (CategoricalPullback.π₁ (generalPathTarget F m) (generalPathSource F l) ⋙ generalPathSource F m)

/-- Actual associativity equivalence on independently-universed path groupoids. -/
def generalPathAssociator (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) :
    GeneralPathTripleLeft F n m l ≌ GeneralPathTripleRight F n m l where
  functor :=
    { obj := fun x => ⟨x.fst.fst, ⟨x.fst.snd, x.snd, x.iso⟩, x.fst.iso⟩
      map := fun a => ⟨a.fst.fst, ⟨a.fst.snd, a.snd, a.w⟩, a.fst.w⟩
      map_id := by intro; rfl
      map_comp := by intros; rfl }
  inverse :=
    { obj := fun x => ⟨⟨x.fst, x.snd.fst, x.iso⟩, x.snd.snd, x.snd.iso⟩
      map := fun a => ⟨⟨a.fst, a.snd.fst, a.w⟩, a.snd.snd, a.snd.w⟩
      map_id := by intro; rfl
      map_comp := by intros; rfl }
  unitIso := NatIso.ofComponents (fun x => Iso.refl x) (by
    intro x y f
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    simp)
  counitIso := NatIso.ofComponents (fun x => Iso.refl x) (by
    intro x y f
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    simp)

/-- Left-associated triple evaluation inserts both specified identifications. -/
noncomputable def generalTripleLeftEvaluate (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) :
    GeneralPathTripleLeft F n m l ⥤ ChangeGroupoid C :=
  Core.functorToCore
    { obj := fun x => Arrow.mk
        ((((generalPathEvaluate F n).obj x.fst.fst).of.hom ≫ x.fst.iso.hom.iso.hom ≫
          ((generalPathEvaluate F m).obj x.fst.snd).of.hom) ≫ x.iso.hom.iso.hom ≫
            ((generalPathEvaluate F l).obj x.snd).of.hom)
      map := fun {x y} a =>
        let p := ((generalJoinEvaluate F n m).map a.fst).iso.hom
        let q := ((generalPathEvaluate F l).map a.snd).iso.hom
        have middle : p.right ≫ y.iso.hom.iso.hom = x.iso.hom.iso.hom ≫ q.left :=
          congrArg (fun f => (CoreHom.iso f).hom) a.w
        Arrow.homMk p.left q.right
          (paste_arrow_squares p q (glue := x.iso.hom.iso.hom) (glue' := y.iso.hom.iso.hom) middle)
      map_id := by
        intro x
        apply Arrow.hom_ext
        · simp [generalJoinEvaluate]
        · simp
      map_comp := by intros; apply Arrow.hom_ext <;> simp }

/-- Right-associated triple evaluation uses exactly the same edges and glues. -/
noncomputable def generalTripleRightEvaluate (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) :
    GeneralPathTripleRight F n m l ⥤ ChangeGroupoid C :=
  Core.functorToCore
    { obj := fun x => Arrow.mk
        (((generalPathEvaluate F n).obj x.fst).of.hom ≫ x.iso.hom.iso.hom ≫
          (((generalPathEvaluate F m).obj x.snd.fst).of.hom ≫ x.snd.iso.hom.iso.hom ≫
            ((generalPathEvaluate F l).obj x.snd.snd).of.hom))
      map := fun {x y} a =>
        let p := ((generalPathEvaluate F n).map a.fst).iso.hom
        let q := ((generalJoinEvaluate F m l).map a.snd).iso.hom
        have middle : p.right ≫ y.iso.hom.iso.hom = x.iso.hom.iso.hom ≫ q.left :=
          congrArg (fun f => (CoreHom.iso f).hom) a.w
        Arrow.homMk p.left q.right
          (paste_arrow_squares p q (glue := x.iso.hom.iso.hom) (glue' := y.iso.hom.iso.hom) middle)
      map_id := by
        intro x
        apply Arrow.hom_ext
        · simp
        · simp [generalJoinEvaluate]
      map_comp := by intros; apply Arrow.hom_ext <;> simp }

/-- Associativity of path concatenation commutes with composite-arrow evaluation. -/
theorem generalPath_associator_evaluate (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) :
    Nonempty (generalTripleLeftEvaluate F n m l ≅
      (generalPathAssociator F n m l).functor ⋙ generalTripleRightEvaluate F n m l) := by
  refine ⟨NatIso.ofComponents (fun x => Core.isoMk (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
    simp [generalTripleLeftEvaluate, generalTripleRightEvaluate, generalPathAssociator, Category.assoc]))) ?_⟩
  intro x y f
  apply Core.hom_ext
  apply Arrow.hom_ext <;>
    simp [generalTripleLeftEvaluate, generalTripleRightEvaluate, generalPathAssociator, generalJoinEvaluate]

/-- Erasing the middle empty path composes the two specified identifications. -/
def generalEraseMiddleZeroLeft (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    GeneralPathTripleLeft F n 0 m ⥤ GeneralPathJoin F n m where
  obj x := ⟨x.fst.fst, x.snd, x.fst.iso ≪≫ x.iso⟩
  map {x y} a := ⟨a.fst.fst, a.snd, by
    have first := a.fst.w
    have second : (generalPathSource F 0).map a.fst.snd ≫ y.iso.hom =
        x.iso.hom ≫ (generalPathSource F m).map a.snd := a.w
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% first, second]⟩
  map_id := by intro; rfl
  map_comp := by intros; rfl

/-- The other route around the unit/associator triangle. -/
def generalEraseMiddleZeroRight (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    GeneralPathTripleRight F n 0 m ⥤ GeneralPathJoin F n m where
  obj x := ⟨x.fst, x.snd.snd, x.iso ≪≫ x.snd.iso⟩
  map {x y} a := ⟨a.fst, a.snd.snd, by
    have first : (generalPathTarget F n).map a.fst ≫ y.iso.hom =
        x.iso.hom ≫ (generalPathTarget F 0).map a.snd.fst := a.w
    have second := a.snd.w
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% first, second]⟩
  map_id := by intro; rfl
  map_comp := by intros; rfl

/-- The full unit/associator triangle, including all comparison arrows. -/
theorem generalPath_middle_zero_triangle (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    (generalPathAssociator F n 0 m).functor ⋙ generalEraseMiddleZeroRight F n m =
      generalEraseMiddleZeroLeft F n m := by
  rfl

/-- Unit erasure is compatible with actual composite-arrow evaluation. -/
theorem generalPath_middle_zero_evaluate (F : E ⥤ ChangeGroupoid C) (n m : ℕ) :
    Nonempty (generalTripleLeftEvaluate F n 0 m ≅
      generalEraseMiddleZeroLeft F n m ⋙ generalJoinEvaluate F n m) := by
  refine ⟨NatIso.ofComponents (fun x => Core.isoMk (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
    simp [generalTripleLeftEvaluate, generalEraseMiddleZeroLeft, generalJoinEvaluate,
      generalPathEvaluate_zero, Category.assoc]
    exact congrArg
      (fun q => ((generalPathEvaluate F n).obj x.fst.fst).of.hom ≫ x.fst.iso.hom.iso.hom ≫ q)
      (Category.id_comp (x.iso.hom.iso.hom ≫ ((generalPathEvaluate F m).obj x.snd).of.hom)).symm))) ?_⟩
  intro x y f
  apply Core.hom_ext
  apply Arrow.hom_ext <;> simp [generalTripleLeftEvaluate, generalEraseMiddleZeroLeft, generalJoinEvaluate]

/-- A tuple of vertex models is the actual discrete diagram, retaining every
component automorphism instead of replacing it by an object predicate. -/
def pathVertexTuple {I : Type i} (x : I → ModelGroupoid C) : Core (Discrete I ⥤ C) :=
  ⟨Discrete.functor (fun j => (x j).of)⟩

/-- Componentwise comparison of tuples, using the actual model isomorphisms. -/
def pathVertexTupleMap {I : Type i} {x y : I → ModelGroupoid C}
    (a : ∀ j, x j ⟶ y j) : pathVertexTuple x ⟶ pathVertexTuple y :=
  ⟨Discrete.natIso (fun j => (a j.as).iso)⟩

/-- Evaluation at any selected family of initial, final, or intermediate
vertices. The index may be empty, repeated, or arbitrarily small. -/
def generalVertexEvaluation (F : E ⥤ ChangeGroupoid C) (n : ℕ) {I : Type i}
    (position : I → Fin (n + 1)) : GeneralChangePath F n ⥤ Core (Discrete I ⥤ C) where
  obj x := pathVertexTuple (fun j => x.vertex (position j))
  map a := pathVertexTupleMap (fun j => a.vertex (position j))
  map_id := by intro; apply Core.hom_ext; exact NatTrans.ext (funext fun _ => rfl)
  map_comp := by intros; apply Core.hom_ext; exact NatTrans.ext (funext fun _ => rfl)

/-- Main fixed path family of §8.4. Its objects carry specified external
identifications and its comparisons preserve those identifications. -/
abbrev GeneralFixedPath (F : E ⥤ ChangeGroupoid C) (n : ℕ) {I : Type i}
    (position : I → Fin (n + 1)) (fixed : I → C) :=
  EndpointFiber (generalVertexEvaluation F n position) ⟨Discrete.functor fixed⟩

/-- Constructor API retains each separately specified external identification. -/
def generalFixedPathObj (F : E ⥤ ChangeGroupoid C) (n : ℕ) {I : Type i}
    (position : I → Fin (n + 1)) (fixed : I → C) (x : GeneralChangePath F n)
    (α : ∀ j, (x.vertex (position j)).of ≅ fixed j) : GeneralFixedPath F n position fixed :=
  endpointFiberObj _ _ x (Core.isoMk (Discrete.natIso (fun j => α j.as)))

/-- Read a specified external identification at any chosen vertex. -/
def generalFixedIdentification {F : E ⥤ ChangeGroupoid C} {n : ℕ} {I : Type i}
    {position : I → Fin (n + 1)} {fixed : I → C}
    (x : GeneralFixedPath F n position fixed) (j : I) :
    (x.fst.vertex (position j)).of ≅ fixed j := x.iso.hom.iso.app ⟨j⟩

/-- Fixed comparisons satisfy alpha' composed with the vertex comparison equals
alpha, at every designated stage. This cuts down automorphisms as required. -/
theorem generalFixedPath_comparison {F : E ⥤ ChangeGroupoid C} {n : ℕ} {I : Type i}
    {position : I → Fin (n + 1)} {fixed : I → C}
    {x y : GeneralFixedPath F n position fixed} (γ : x ⟶ y) (j : I) :
    (γ.fst.vertex (position j)).iso.hom ≫ (generalFixedIdentification y j).hom =
      (generalFixedIdentification x j).hom := by
  let G := generalVertexEvaluation F n position
  let z : Core (Discrete I ⥤ C) := ⟨Discrete.functor fixed⟩
  exact congrArg (fun p : G.obj x.fst ⟶ z => p.iso.hom.app ⟨j⟩)
    (endpointFiber_hom_condition G z γ)

/-- Forgetting fixed identifications retains the original complete path record. -/
def generalFixedPathForget (F : E ⥤ ChangeGroupoid C) (n : ℕ) {I : Type i}
    (position : I → Fin (n + 1)) (fixed : I → C) :
    GeneralFixedPath F n position fixed ⥤ GeneralChangePath F n :=
  CategoricalPullback.π₁ _ _

/-- Composite-arrow evaluation of the actual fixed-identification family. -/
noncomputable def generalFixedPathEvaluate (F : E ⥤ ChangeGroupoid C) (n : ℕ) {I : Type i}
    (position : I → Fin (n + 1)) (fixed : I → C) :
    GeneralFixedPath F n position fixed ⥤ ChangeGroupoid C :=
  generalFixedPathForget F n position fixed ⋙ generalPathEvaluate F n

/-- Evaluation conditions are imposed only after the specified external
identifications have become data, so evaluation may depend on alpha. -/
abbrev GeneralFixedEvaluatedPath (F : E ⥤ ChangeGroupoid C) (n : ℕ) {I : Type i}
    (position : I → Fin (n + 1)) (fixed : I → C) {Value : Type v}
    (evaluation : GeneralFixedPath F n position fixed ⥤ Discrete Value) (allowed : Set Value) :=
  ConditionalFiber (generalVertexEvaluation F n position) ⟨Discrete.functor fixed⟩ evaluation allowed

/-- Constructor API for an allowed evaluation of a complete fixed path,
including its externally specified identifications. -/
def generalFixedEvaluatedPathObj (F : E ⥤ ChangeGroupoid C) (n : ℕ) {I : Type i}
    (position : I → Fin (n + 1)) (fixed : I → C) {Value : Type v}
    (evaluation : GeneralFixedPath F n position fixed ⥤ Discrete Value) (allowed : Set Value)
    (x : GeneralFixedPath F n position fixed) (hx : (evaluation.obj x).as ∈ allowed) :
    GeneralFixedEvaluatedPath F n position fixed evaluation allowed :=
  ⟨x, ⟨⟨(evaluation.obj x).as, hx⟩⟩, Iso.refl _⟩

/-- A comparison preserves the evaluation value even when there are no fixed
vertices. -/
theorem generalFixedEvaluatedPath_value_eq {F : E ⥤ ChangeGroupoid C} {n : ℕ} {I : Type i}
    {position : I → Fin (n + 1)} {fixed : I → C} {Value : Type v}
    {evaluation : GeneralFixedPath F n position fixed ⥤ Discrete Value} {allowed : Set Value}
    {x y : GeneralFixedEvaluatedPath F n position fixed evaluation allowed} (γ : x ⟶ y) :
    x.snd.as = y.snd.as :=
  Discrete.eq_of_hom γ.snd

/-- Fixed/evaluated comparisons preserve every external alpha and the chosen
allowed evaluation value; these are equations in the actual two fibers. -/
theorem generalFixedEvaluatedPath_comparison {F : E ⥤ ChangeGroupoid C} {n : ℕ} {I : Type i}
    {position : I → Fin (n + 1)} {fixed : I → C} {Value : Type v}
    {evaluation : GeneralFixedPath F n position fixed ⥤ Discrete Value} {allowed : Set Value}
    {x y : GeneralFixedEvaluatedPath F n position fixed evaluation allowed} (γ : x ⟶ y) (j : I) :
    (γ.fst.fst.vertex (position j)).iso.hom ≫ (generalFixedIdentification y.fst j).hom =
      (generalFixedIdentification x.fst j).hom ∧ x.snd.as = y.snd.as := by
  exact ⟨generalFixedPath_comparison γ.fst j, generalFixedEvaluatedPath_value_eq γ⟩

/-- Every comparison in the single-vertex fixed empty-path family is unique. -/
theorem generalFixedPath_zero_unique_comparison (F : E ⥤ ChangeGroupoid C) (a : C)
    (x y : GeneralFixedPath F 0 (fun _ : PUnit => (0 : Fin 1)) (fun _ => a)) :
    ∃ γ : x ⟶ y, ∀ δ : x ⟶ y, δ = γ := by
  let α := generalFixedIdentification x PUnit.unit
  let β := generalFixedIdentification y PUnit.unit
  let f := emptyPathComparison x.fst y.fst (CoreHom.mk (α ≪≫ β.symm))
  let γ := endpointFiberHom _ _ f (by
    apply Core.hom_ext
    apply NatTrans.ext
    funext j
    rcases j with ⟨⟨⟩⟩
    change (α.hom ≫ β.inv) ≫ β.hom = α.hom
    simp)
  refine ⟨γ, fun δ => CategoricalPullback.hom_ext ?_ (Subsingleton.elim _ _)⟩
  apply emptyPath_hom_ext
  apply Core.hom_ext
  apply (cancel_mono β.hom).mp
  exact (generalFixedPath_comparison δ PUnit.unit).trans (generalFixedPath_comparison γ PUnit.unit).symm

/-- Fixing the only vertex of an empty path gives a terminal groupoid,
including when the model has arbitrary nontrivial automorphisms. -/
theorem generalFixedPath_zero_terminal (F : E ⥤ ChangeGroupoid C) (a : C) :
    Nonempty (GeneralFixedPath F 0 (fun _ : PUnit => (0 : Fin 1)) (fun _ => a) ≌
      Discrete PUnit) := by
  let P := GeneralFixedPath F 0 (fun _ : PUnit => (0 : Fin 1)) (fun _ => a)
  let h : P ⥤ Discrete PUnit := (Functor.const P).obj ⟨PUnit.unit⟩
  let x : P := generalFixedPathObj F 0 _ _ (generalEmptyPath F ⟨a⟩) (fun _ => Iso.refl _)
  letI : h.IsEquivalence :=
    { faithful := ⟨fun {p q} f g _ => by
        obtain ⟨r, unique⟩ := generalFixedPath_zero_unique_comparison F a p q
        exact (unique f).trans (unique g).symm⟩
      full := ⟨fun {p q} f => by
        obtain ⟨r, _⟩ := generalFixedPath_zero_unique_comparison F a p q
        exact ⟨r, Subsingleton.elim _ _⟩⟩
      essSurj := h.essSurj_of_surj (fun y => ⟨x, Subsingleton.elim _ _⟩) }
  exact ⟨h.asEquivalence⟩

/-- With no external fixed vertices the fixed-identification family recovers
all original paths and all comparisons, even for empty model categories. -/
theorem generalFixedPath_empty_index (F : E ⥤ ChangeGroupoid C) (n : ℕ) :
    Nonempty (GeneralFixedPath F n (fun j : PEmpty => j.elim) (fun j => j.elim) ≌
      GeneralChangePath F n) := by
  let h := generalFixedPathForget F n (fun j : PEmpty => j.elim) (fun j => j.elim)
  letI : h.IsEquivalence :=
    { faithful := ⟨fun {_ _} _ _ eq => CategoricalPullback.hom_ext eq (Subsingleton.elim _ _)⟩
      full := ⟨fun {x y} f => ⟨endpointFiberHom _ _ f (by
        apply Core.hom_ext
        apply NatTrans.ext
        funext j
        exact j.as.elim), rfl⟩⟩
      essSurj := h.essSurj_of_surj (fun x =>
        ⟨generalFixedPathObj F n _ _ x (fun j => j.elim), rfl⟩) }
  exact ⟨h.asEquivalence⟩

/-- Selecting fewer fixed vertices retains the specified identifications
at those vertices, rather than forgetting them to a predicate. -/
def generalFixedPathRestrict (F : E ⥤ ChangeGroupoid C) (n : ℕ) {I : Type i}
    (position : I → Fin (n + 1)) (fixed : I → C) {J : Type v} (select : J → I) :
    GeneralFixedPath F n position fixed ⥤
      GeneralFixedPath F n (position ∘ select) (fixed ∘ select) where
  obj x := generalFixedPathObj F n _ _ x.fst (fun j => generalFixedIdentification x (select j))
  map γ := endpointFiberHom _ _ γ.fst (by
    apply Core.hom_ext
    apply NatTrans.ext
    funext j
    exact generalFixedPath_comparison γ (select j.as))
  map_id := by intro; exact CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp := by intros; exact CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- Choose a vertex of either path in a glued pair so §8.4 can impose conditions on either copy of
the junction. -/
private def joinVertex {F : E ⥤ ChangeGroupoid C} {n m : ℕ}
    (x : GeneralPathJoin F n m) : Fin (n + 1) ⊕ Fin (m + 1) → ModelGroupoid C
  | .inl k => x.fst.vertex k
  | .inr k => x.snd.vertex k

/-- Read the corresponding component of a pullback comparison for the chosen vertex evaluation in
§8.4. -/
private def joinVertexMap {F : E ⥤ ChangeGroupoid C} {n m : ℕ}
    {x y : GeneralPathJoin F n m} (a : x ⟶ y) :
    (p : Fin (n + 1) ⊕ Fin (m + 1)) → joinVertex x p ⟶ joinVertex y p
  | .inl k => a.fst.vertex k
  | .inr k => a.snd.vertex k

/-- Vertex evaluation before normalizing a concatenated path; both sides'
records and the connecting isomorphism remain present. -/
def generalJoinVertexEvaluation (F : E ⥤ ChangeGroupoid C) (n m : ℕ) {I : Type i}
    (position : I → Fin (n + 1) ⊕ Fin (m + 1)) :
    GeneralPathJoin F n m ⥤ Core (Discrete I ⥤ C) where
  obj x := pathVertexTuple (fun j => joinVertex x (position j))
  map a := pathVertexTupleMap (fun j => joinVertexMap a (position j))
  map_id x := by
    have h (p : Fin (n + 1) ⊕ Fin (m + 1)) :
        (joinVertexMap (𝟙 x) p).iso.hom = 𝟙 (joinVertex x p).of := by
      cases p <;> rfl
    apply Core.hom_ext
    exact NatTrans.ext (funext fun j => h (position j.as))
  map_comp f g := by
    have h (p : Fin (n + 1) ⊕ Fin (m + 1)) :
        (joinVertexMap (f ≫ g) p).iso.hom =
          (joinVertexMap f p).iso.hom ≫ (joinVertexMap g p).iso.hom := by
      cases p <;> rfl
    apply Core.hom_ext
    exact NatTrans.ext (funext fun j => h (position j.as))

/-- The actual fixed-identification family of concatenated paths. -/
abbrev GeneralFixedJoin (F : E ⥤ ChangeGroupoid C) (n m : ℕ) {I : Type i}
    (position : I → Fin (n + 1) ⊕ Fin (m + 1)) (fixed : I → C) :=
  EndpointFiber (generalJoinVertexEvaluation F n m position) ⟨Discrete.functor fixed⟩

/-- The index of each old vertex in a length-addition presentation. The
shared vertex appears twice in the source tuple, with its specified glue. -/
def generalConcatPosition (n m : ℕ) : Fin (n + 1) ⊕ Fin (m + 1) → Fin (n + m + 1)
  | .inl j => ⟨j.val, by omega⟩
  | .inr j => ⟨n + j.val, by omega⟩

/-- Actual concatenation of externally fixed paths. The output retains both
families of external identifications as well as the given middle glue. -/
def generalFixedConcatFactors (F : E ⥤ ChangeGroupoid C) (n m : ℕ)
    {I : Type i} (p : I → Fin (n + 1)) (a : I → C)
    {J : Type v} (q : J → Fin (m + 1)) (b : J → C) :
    CategoricalPullback
      (generalFixedPathForget F n p a ⋙ generalPathTarget F n)
      (generalFixedPathForget F m q b ⋙ generalPathSource F m) ⥤
      GeneralFixedJoin F n m (Sum.elim (fun j => Sum.inl (p j)) (fun j => Sum.inr (q j)))
        (Sum.elim a b) where
  obj x := endpointFiberObj _ _ ⟨x.fst.fst, x.snd.fst, x.iso⟩
    (Core.isoMk (Discrete.natIso (fun j => by
      rcases j with ⟨j⟩
      cases j with
      | inl k => exact generalFixedIdentification x.fst k
      | inr k => exact generalFixedIdentification x.snd k)))
  map γ := endpointFiberHom _ _ ⟨γ.fst.fst, γ.snd.fst, γ.w⟩ (by
    apply Core.hom_ext
    apply NatTrans.ext
    funext j
    rcases j with ⟨j | j⟩
    · exact generalFixedPath_comparison γ.fst j
    · exact generalFixedPath_comparison γ.snd j)
  map_id := by intro; exact CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp := by intros; exact CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- An identification-dependent evaluation is transferred on the same pullback records. -/
private def pullbackEvaluatedEquivalence {A A' : Type*} [Category* A] [Category* A']
    (L : A ⥤ A') [L.IsEquivalence] {Value : Type v} (evaluation : A' ⥤ Discrete Value)
    (allowed : Set Value) :
    CategoricalPullback (L ⋙ evaluation) (Discrete.functor (fun e : allowed => Discrete.mk e.val)) ≌
      CategoricalPullback evaluation (Discrete.functor (fun e : allowed => Discrete.mk e.val)) := by
  let H := Discrete.functor (fun e : allowed => Discrete.mk e.val)
  let Q := pullbackMap (F := L ⋙ evaluation) (G := H) (F' := evaluation) (G' := H)
    L (𝟭 (Discrete Value)) (𝟭 (Discrete allowed)) (Iso.refl _) (Iso.refl _)
  letI : Q.IsEquivalence := pullbackLeft_isEquivalence (Iso.refl _)
  exact Q.asEquivalence

/-- Read a position in either block from the original path, retaining both labels of the cut for
fixed conditions in §8.4. -/
private def splitVertexAt {F : E ⥤ ChangeGroupoid C} {n m : ℕ} (x : GeneralChangePath F (n + m)) :
    Fin (n + 1) ⊕ Fin (m + 1) → ModelGroupoid C
  | .inl i => x.vertex (firstPathVertex m i)
  | .inr i => x.vertex (Fin.natAdd n i)

/-- Select the vertex map of a path comparison at a given block position to check naturality of
evaluation in §8.4. -/
private def splitVertexAtMap {F : E ⥤ ChangeGroupoid C} {n m : ℕ} {x y : GeneralChangePath F (n + m)}
    (f : x ⟶ y) : (p : Fin (n + 1) ⊕ Fin (m + 1)) → splitVertexAt x p ⟶ splitVertexAt y p
  | .inl i => f.vertex (firstPathVertex m i)
  | .inr i => f.vertex (Fin.natAdd n i)

/-- Identify each block position with its concatenated index by identity isomorphisms for the
evaluation comparison in §8.4. -/
private def splitVertexAtIso {F : E ⥤ ChangeGroupoid C} {n m : ℕ} (x : GeneralChangePath F (n + m)) :
    (p : Fin (n + 1) ⊕ Fin (m + 1)) → (x.vertex (generalConcatPosition n m p)).of ≅ (splitVertexAt x p).of
  | .inl _ => Iso.refl _
  | .inr _ => Iso.refl _

/-- For any chosen family of positions, compare evaluating the path of §8.4 directly and evaluating
its two blocks. -/
private def splitVertexEvaluation (F : E ⥤ ChangeGroupoid C) (n m : ℕ) {J : Type i}
    (position : J → Fin (n + 1) ⊕ Fin (m + 1)) :
    generalVertexEvaluation F (n + m) (generalConcatPosition n m ∘ position) ≅
      splitPath F n m ⋙ generalJoinVertexEvaluation F n m position := by
  refine NatIso.ofComponents (fun x => Core.isoMk (Discrete.natIso (fun j => splitVertexAtIso x (position j.as)))) ?_
  intro x y f
  apply Core.hom_ext
  apply NatTrans.ext
  funext j
  have square (p : Fin (n + 1) ⊕ Fin (m + 1)) :
      (f.vertex (generalConcatPosition n m p)).iso.hom ≫ (splitVertexAtIso y p).hom =
        (splitVertexAtIso x p).hom ≫ (splitVertexAtMap f p).iso.hom := by
    cases p <;> simp [splitVertexAtIso, splitVertexAtMap, generalConcatPosition, firstPathVertex, Fin.natAdd]
  exact square (position j.as)

/-- Normalization of length-addition preserves every selected vertex together
with its external identification, and its evaluated composite arrow.
The equivalences are constructed from the path data, not supplied as premises. -/
theorem generalFixedJoin_normalization (F : E ⥤ ChangeGroupoid C) (n m : ℕ)
    {I : Type i} (position : I → Fin (n + 1) ⊕ Fin (m + 1)) (fixed : I → C) :
    ∃ q : GeneralPathJoin F n m ≌ GeneralChangePath F (n + m),
    ∃ r : GeneralFixedJoin F n m position fixed ≌
      GeneralFixedPath F (n + m) (generalConcatPosition n m ∘ position) fixed,
      Nonempty (r.functor ⋙ generalFixedPathForget F (n + m) _ fixed ≅
        CategoricalPullback.π₁ _ _ ⋙ q.functor) ∧
      Nonempty (q.functor ⋙ generalPathEvaluate F (n + m) ≅ generalJoinEvaluate F n m) ∧
      (∃ ν : q.functor ⋙ generalVertexEvaluation F (n + m)
        (generalConcatPosition n m ∘ position) ≅ generalJoinVertexEvaluation F n m position,
        ∀ x, HEq (r.functor.obj x).iso (ν.app x.fst ≪≫ x.iso)) := by
  let q := (splitPathEquivalence F n m).symm
  let ν : q.functor ⋙ generalVertexEvaluation F (n + m) (generalConcatPosition n m ∘ position) ≅
      generalJoinVertexEvaluation F n m position :=
    unsplitIso (splitPathEquivalence F n m) (splitVertexEvaluation F n m position)
  let L : GeneralFixedJoin F n m position fixed ⥤
      GeneralFixedPath F (n + m) (generalConcatPosition n m ∘ position) fixed :=
    pullbackMap q.functor (𝟭 _) (𝟭 _) ν (Iso.refl _)
  letI : L.IsEquivalence := pullbackLeft_isEquivalence ν
  refine ⟨q, L.asEquivalence, ⟨Iso.refl _⟩, ⟨unsplitIso (splitPathEquivalence F n m) (splitEvaluation F n m)⟩,
    ν, fun x => ?_⟩
  apply heq_of_eq
  apply Iso.ext
  simp [L, pullbackMap, Functor.mapIso]

/-- Evaluation conditions depending on the external identifications transfer
along the constructed fixed concatenation equivalence by actual pullback. -/
theorem generalFixedJoin_evaluated_normalization (F : E ⥤ ChangeGroupoid C) (n m : ℕ)
    {I : Type i} (position : I → Fin (n + 1) ⊕ Fin (m + 1)) (fixed : I → C) :
    ∃ r : GeneralFixedJoin F n m position fixed ≌
      GeneralFixedPath F (n + m) (generalConcatPosition n m ∘ position) fixed,
      ∀ {Value : Type v}
        (evaluation : GeneralFixedPath F (n + m) (generalConcatPosition n m ∘ position) fixed ⥤ Discrete Value)
        (allowed : Set Value),
        Nonempty (ConditionalFiber (generalJoinVertexEvaluation F n m position)
          ⟨Discrete.functor fixed⟩ (r.functor ⋙ evaluation) allowed ≌
          GeneralFixedEvaluatedPath F (n + m) (generalConcatPosition n m ∘ position) fixed evaluation allowed) := by
  obtain ⟨_, r, _⟩ := generalFixedJoin_normalization F n m position fixed
  exact ⟨r, fun evaluation allowed => ⟨pullbackEvaluatedEquivalence r.functor evaluation allowed⟩⟩

/-- Left units specialize to the externally fixed path family. The associated
evaluation filter may depend on the retained fixed identifications. -/
theorem generalFixedPath_left_unit (F : E ⥤ ChangeGroupoid C) (n : ℕ)
    {I : Type i} (position : I → Fin (n + 1)) (fixed : I → C) :
    ∃ r : GeneralFixedJoin F 0 n (fun j => Sum.inr (position j)) fixed ≌
      GeneralFixedPath F n position fixed,
      (∀ x, (r.functor.obj x).fst = x.fst.snd ∧ HEq (r.functor.obj x).iso x.iso) ∧
      Nonempty (r.functor ⋙ generalFixedPathEvaluate F n position fixed ≅
        CategoricalPullback.π₁ _ _ ⋙ generalJoinEvaluate F 0 n) ∧
      ∀ {Value : Type v} (evaluation : GeneralFixedPath F n position fixed ⥤ Discrete Value)
        (allowed : Set Value),
        Nonempty (ConditionalFiber (generalJoinVertexEvaluation F 0 n (fun j => Sum.inr (position j)))
          ⟨Discrete.functor fixed⟩ (r.functor ⋙ evaluation) allowed ≌
          GeneralFixedEvaluatedPath F n position fixed evaluation allowed) := by
  let q := generalLeftUnitor F n
  let ν : q.functor ⋙ generalVertexEvaluation F n position ≅
      generalJoinVertexEvaluation F 0 n (fun j => Sum.inr (position j)) := Iso.refl _
  let r : GeneralFixedJoin F 0 n (fun j => Sum.inr (position j)) fixed ⥤
      GeneralFixedPath F n position fixed := pullbackMap q.functor (𝟭 _) (𝟭 _) ν (Iso.refl _)
  letI : r.IsEquivalence := pullbackLeft_isEquivalence ν
  refine ⟨r.asEquivalence, fun x => ⟨rfl, ?_⟩, ?_, fun evaluation allowed => ?_⟩
  · apply heq_of_eq
    apply Iso.ext
    simp [r, q, ν, pullbackMap, Functor.mapIso]
  · exact ⟨isoWhiskerLeft (CategoricalPullback.π₁ _ _) (generalLeftUnitEvaluation F n)⟩
  · exact ⟨pullbackEvaluatedEquivalence r evaluation allowed⟩

/-- Right units specialize to the externally fixed path family and its
identification-dependent evaluation filter. -/
theorem generalFixedPath_right_unit (F : E ⥤ ChangeGroupoid C) (n : ℕ)
    {I : Type i} (position : I → Fin (n + 1)) (fixed : I → C) :
    ∃ r : GeneralFixedJoin F n 0 (fun j => Sum.inl (position j)) fixed ≌
      GeneralFixedPath F n position fixed,
      (∀ x, (r.functor.obj x).fst = x.fst.fst ∧ HEq (r.functor.obj x).iso x.iso) ∧
      Nonempty (r.functor ⋙ generalFixedPathEvaluate F n position fixed ≅
        CategoricalPullback.π₁ _ _ ⋙ generalJoinEvaluate F n 0) ∧
      ∀ {Value : Type v} (evaluation : GeneralFixedPath F n position fixed ⥤ Discrete Value)
        (allowed : Set Value),
        Nonempty (ConditionalFiber (generalJoinVertexEvaluation F n 0 (fun j => Sum.inl (position j)))
          ⟨Discrete.functor fixed⟩ (r.functor ⋙ evaluation) allowed ≌
          GeneralFixedEvaluatedPath F n position fixed evaluation allowed) := by
  let q := generalRightUnitor F n
  let ν : q.functor ⋙ generalVertexEvaluation F n position ≅
      generalJoinVertexEvaluation F n 0 (fun j => Sum.inl (position j)) := Iso.refl _
  let r : GeneralFixedJoin F n 0 (fun j => Sum.inl (position j)) fixed ⥤
      GeneralFixedPath F n position fixed := pullbackMap q.functor (𝟭 _) (𝟭 _) ν (Iso.refl _)
  letI : r.IsEquivalence := pullbackLeft_isEquivalence ν
  refine ⟨r.asEquivalence, fun x => ⟨rfl, ?_⟩, ?_, fun evaluation allowed => ?_⟩
  · apply heq_of_eq
    apply Iso.ext
    simp [r, q, ν, pullbackMap, Functor.mapIso]
  · exact ⟨isoWhiskerLeft (CategoricalPullback.π₁ _ _) (generalRightUnitEvaluation F n)⟩
  · exact ⟨pullbackEvaluatedEquivalence r evaluation allowed⟩

/-- Select a vertex from the three paths of a left-associated join to track fixed data under
reassociation in §8.4. -/
private def tripleLeftVertex {F : E ⥤ ChangeGroupoid C} {n m l : ℕ}
    (x : GeneralPathTripleLeft F n m l) : Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1)) → ModelGroupoid C
  | .inl k => x.fst.fst.vertex k
  | .inr (.inl k) => x.fst.snd.vertex k
  | .inr (.inr k) => x.snd.vertex k

/-- Project a comparison of left-associated joins to the selected block and vertex for functorial
evaluation in §8.4. -/
private def tripleLeftVertexMap {F : E ⥤ ChangeGroupoid C} {n m l : ℕ}
    {x y : GeneralPathTripleLeft F n m l} (a : x ⟶ y) :
    (p : Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) → tripleLeftVertex x p ⟶ tripleLeftVertex y p
  | .inl k => a.fst.fst.vertex k
  | .inr (.inl k) => a.fst.snd.vertex k
  | .inr (.inr k) => a.snd.vertex k

/-- Selected vertices of left-parenthesized path triples, with independent index universe. -/
def generalTripleVertexEvaluationLeft (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) {I : Type i}
    (position : I → Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) :
    GeneralPathTripleLeft F n m l ⥤ Core (Discrete I ⥤ C) where
  obj x := pathVertexTuple (fun j => tripleLeftVertex x (position j))
  map a := pathVertexTupleMap (fun j => tripleLeftVertexMap a (position j))
  map_id x := by
    have h (p : Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) :
        (tripleLeftVertexMap (𝟙 x) p).iso.hom = 𝟙 (tripleLeftVertex x p).of := by
      rcases p with _ | (_ | _) <;> rfl
    apply Core.hom_ext
    exact NatTrans.ext (funext fun j => h (position j.as))
  map_comp f g := by
    have h (p : Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) :
        (tripleLeftVertexMap (f ≫ g) p).iso.hom =
          (tripleLeftVertexMap f p).iso.hom ≫ (tripleLeftVertexMap g p).iso.hom := by
      rcases p with _ | (_ | _) <;> rfl
    apply Core.hom_ext
    exact NatTrans.ext (funext fun j => h (position j.as))

/-- Selected vertices of right-parenthesized triples, in the same external order. -/
def generalTripleVertexEvaluationRight (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) {I : Type i}
    (position : I → Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) :
    GeneralPathTripleRight F n m l ⥤ Core (Discrete I ⥤ C) :=
  (generalPathAssociator F n m l).inverse ⋙ generalTripleVertexEvaluationLeft F n m l position

/-- The existing path associator transports the actual fixed identifications
componentwise, with no additional equivalence hypothesis. -/
def generalFixedPathAssociator (F : E ⥤ ChangeGroupoid C) (n m l : ℕ) {I : Type i}
    (position : I → Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) (fixed : I → C) :
    EndpointFiber (generalTripleVertexEvaluationLeft F n m l position) ⟨Discrete.functor fixed⟩ ⥤
      EndpointFiber (generalTripleVertexEvaluationRight F n m l position) ⟨Discrete.functor fixed⟩ :=
  endpointFiberMap (generalPathAssociator F n m l).functor (𝟭 _)
    (NatIso.ofComponents (fun x => Core.isoMk (Discrete.natIso (fun j => Iso.refl _))) (by
      intro x y f
      apply Core.hom_ext
      apply NatTrans.ext
      funext j
      change (tripleLeftVertexMap f (position j.as)).iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ (tripleLeftVertexMap f (position j.as)).iso.hom
      simp))
    _ _ (Iso.refl _)

/-- Fixed associativity recovers all comparisons and preserves every external identification. -/
theorem generalFixedPathAssociator_isEquivalence (F : E ⥤ ChangeGroupoid C) (n m l : ℕ)
    {I : Type i} (position : I → Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) (fixed : I → C) :
    (generalFixedPathAssociator F n m l position fixed).IsEquivalence := by
  unfold generalFixedPathAssociator
  apply pullbackLeft_isEquivalence

/-- The constructed fixed associator preserves every specified external
identification itself, in addition to recovering all comparison arrows. -/
theorem generalFixedPathAssociator_identification (F : E ⥤ ChangeGroupoid C) (n m l : ℕ)
    {I : Type i} (position : I → Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) (fixed : I → C)
    (x : EndpointFiber (generalTripleVertexEvaluationLeft F n m l position) ⟨Discrete.functor fixed⟩) :
    HEq ((generalFixedPathAssociator F n m l position fixed).obj x).iso x.iso := by
  apply heq_of_eq
  apply Iso.ext
  apply Core.hom_ext
  apply NatTrans.ext
  funext j
  change 𝟙 _ ≫ x.iso.hom.iso.hom.app j ≫ 𝟙 _ = x.iso.hom.iso.hom.app j
  simp

/-- The same constructed fixed associator commutes with actual composite-arrow
formation, including the two middle identifications. -/
theorem generalFixedPathAssociator_evaluate (F : E ⥤ ChangeGroupoid C) (n m l : ℕ)
    {I : Type i} (position : I → Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) (fixed : I → C) :
    Nonempty (generalFixedPathAssociator F n m l position fixed ⋙
      CategoricalPullback.π₁ _ _ ⋙ generalTripleRightEvaluate F n m l ≅
        CategoricalPullback.π₁ _ _ ⋙ generalTripleLeftEvaluate F n m l) := by
  obtain ⟨comparison⟩ := generalPath_associator_evaluate F n m l
  exact ⟨isoWhiskerLeft (CategoricalPullback.π₁ _ _) comparison.symm⟩

/-- The fixed associator also recovers identification-dependent evaluated fibers;
only the evaluation is pulled back along the actual constructed functor. -/
theorem generalFixedPathAssociator_evaluated (F : E ⥤ ChangeGroupoid C) (n m l : ℕ)
    {I : Type i} (position : I → Fin (n + 1) ⊕ (Fin (m + 1) ⊕ Fin (l + 1))) (fixed : I → C)
    {Value : Type v}
    (evaluation : EndpointFiber (generalTripleVertexEvaluationRight F n m l position)
      ⟨Discrete.functor fixed⟩ ⥤ Discrete Value) (allowed : Set Value) :
    Nonempty (ConditionalFiber (generalTripleVertexEvaluationLeft F n m l position)
      ⟨Discrete.functor fixed⟩ (generalFixedPathAssociator F n m l position fixed ⋙ evaluation) allowed ≌
      ConditionalFiber (generalTripleVertexEvaluationRight F n m l position)
        ⟨Discrete.functor fixed⟩ evaluation allowed) := by
  let L := generalFixedPathAssociator F n m l position fixed
  letI : L.IsEquivalence := generalFixedPathAssociator_isEquivalence F n m l position fixed
  exact ⟨pullbackEvaluatedEquivalence L evaluation allowed⟩

/-- Predicate-only helper for properties of complete unconstrained records.
It does not implement external fixed vertices or their specified identifications;
those use `GeneralFixedPath` and `GeneralFixedEvaluatedPath` above. -/
abbrev GeneralConstrainedPath (F : E ⥤ ChangeGroupoid C) (n : ℕ)
    (condition : GeneralChangePath F n → Prop) :=
  CategoryTheory.ObjectProperty.FullSubcategory condition

/-- Predicate filtering retains ambient comparisons. External fixed-data
comparison equations belong to `GeneralFixedPath`, rather than this helper. -/
instance generalConstrainedPathGroupoid (F : E ⥤ ChangeGroupoid C) (n : ℕ)
    (condition : GeneralChangePath F n → Prop) : Groupoid (GeneralConstrainedPath F n condition) where
  toCategory := inferInstance
  inv a := CategoryTheory.ObjectProperty.homMk (Groupoid.inv a.hom)
  inv_comp := by intros; apply CategoryTheory.ObjectProperty.hom_ext; exact Groupoid.inv_comp _
  comp_inv := by intros; apply CategoryTheory.ObjectProperty.hom_ext; exact Groupoid.comp_inv _

/-- Object constructor for §8.4. Evidence of the chosen path condition admits the entire sequence,
including intermediate identifications and step witnesses. -/
def generalConstrainedPathObj (F : E ⥤ ChangeGroupoid C) (n : ℕ)
    (condition : GeneralChangePath F n → Prop) (x : GeneralChangePath F n)
    (hx : condition x) : GeneralConstrainedPath F n condition := ⟨x, hx⟩

variable {C' : Type d} [Category.{dh} C'] {E' : Type f} [Groupoid.{fh} E']

/-- Coefficient and declaration change act on every vertex, rule witness,
and endpoint identification by the supplied semantic comparison. -/
def generalPathMap (F : E ⥤ ChangeGroupoid C) (F' : E' ⥤ ChangeGroupoid C')
    (B : C ⥤ C') (L : E ⥤ E') (η : L ⋙ F' ≅ F ⋙ mapChanges B) (n : ℕ) :
    GeneralChangePath F n ⥤ GeneralChangePath F' n where
  obj x :=
    { vertex := fun i => B.core.obj (x.vertex i)
      edge := fun i => L.obj (x.edge i)
      sourceIso := fun i => B.mapIso (x.sourceIso i) ≪≫
        (Arrow.leftFunc : Arrow C' ⥤ C').mapIso ((η.app (x.edge i)).inv.iso)
      targetIso := fun i =>
        (Arrow.rightFunc : Arrow C' ⥤ C').mapIso ((η.app (x.edge i)).hom.iso) ≪≫
          B.mapIso (x.targetIso i) }
  map {x y} a :=
    { vertex := fun i => B.core.map (a.vertex i)
      edge := fun i => L.map (a.edge i)
      source_comm := by
        intro i
        have w := congrArg (fun f : (F ⋙ mapChanges B).obj (x.edge i) ⟶ (L ⋙ F').obj (y.edge i) =>
          f.iso.hom.left) (η.inv.naturality (a.edge i))
        change B.map ((F.map (a.edge i)).iso.hom.left) ≫ (η.inv.app (y.edge i)).iso.hom.left =
          (η.inv.app (x.edge i)).iso.hom.left ≫ (F'.map (L.map (a.edge i))).iso.hom.left at w
        change B.map (a.vertex i.castSucc).iso.hom ≫
            (B.map (y.sourceIso i).hom ≫ (η.inv.app (y.edge i)).iso.hom.left) =
          (B.map (x.sourceIso i).hom ≫ (η.inv.app (x.edge i)).iso.hom.left) ≫
            (F'.map (L.map (a.edge i))).iso.hom.left
        simp only [Category.assoc]
        rw [← B.map_comp_assoc, a.source_comm i, B.map_comp_assoc, w]
      target_comm := by
        intro i
        have w := congrArg (fun f : (L ⋙ F').obj (x.edge i) ⟶ (F ⋙ mapChanges B).obj (y.edge i) =>
          f.iso.hom.right) (η.hom.naturality (a.edge i))
        change (F'.map (L.map (a.edge i))).iso.hom.right ≫ (η.hom.app (y.edge i)).iso.hom.right =
          (η.hom.app (x.edge i)).iso.hom.right ≫ B.map ((F.map (a.edge i)).iso.hom.right) at w
        change (F'.map (L.map (a.edge i))).iso.hom.right ≫
            ((η.hom.app (y.edge i)).iso.hom.right ≫ B.map (y.targetIso i).hom) =
          ((η.hom.app (x.edge i)).iso.hom.right ≫ B.map (x.targetIso i).hom) ≫ B.map (a.vertex i.succ).iso.hom
        simp only [Category.assoc, reassoc_of% w, ← B.map_comp, a.target_comm i] }
  map_id x := GeneralChangePathHom.ext (funext fun _ => B.core.map_id _) (funext fun _ => L.map_id _)
  map_comp a b := GeneralChangePathHom.ext (funext fun _ => B.core.map_comp _ _) (funext fun _ => L.map_comp _ _)

/-- The rule comparison cancels in an adjacent image square, leaving the actual semantic image. -/
private theorem pathMap_adjacent (F : E ⥤ ChangeGroupoid C) (F' : E' ⥤ ChangeGroupoid C')
    (B : C ⥤ C') (L : E ⥤ E') (η : L ⋙ F' ≅ F ⋙ mapChanges B) (n : ℕ)
    (x : GeneralChangePath F n) (i : Fin n) :
    ((generalPathMap F F' B L η n).obj x).adjacent i = B.map (x.adjacent i) := by
  let t := η.app (x.edge i)
  let a := t.hom.iso
  have invEq : t.inv.iso.hom = a.inv := by
    have cancel : a.hom ≫ t.inv.iso.hom = 𝟙 _ :=
      congrArg (fun f : (L ⋙ F').obj (x.edge i) ⟶ (L ⋙ F').obj (x.edge i) => f.iso.hom) t.hom_inv_id
    exact (cancel_epi a.hom).mp (cancel.trans a.hom_inv_id.symm)
  change (B.map (x.sourceIso i).hom ≫ t.inv.iso.hom.left) ≫
      (F'.obj (L.obj (x.edge i))).of.hom ≫ (a.hom.right ≫ B.map (x.targetIso i).hom) =
    B.map ((x.sourceIso i).hom ≫ (F.obj (x.edge i)).of.hom ≫ (x.targetIso i).hom)
  have square : a.hom.left ≫ B.map (F.obj (x.edge i)).of.hom =
      (F'.obj (L.obj (x.edge i))).of.hom ≫ a.hom.right := Arrow.w a.hom
  have cancel : a.inv.left ≫ (F'.obj (L.obj (x.edge i))).of.hom ≫ a.hom.right =
      B.map (F.obj (x.edge i)).of.hom := by
    rw [← square, ← Category.assoc, Arrow.inv_hom_id_left a, Category.id_comp]
  rw [invEq]
  simp only [Category.assoc, B.map_comp, reassoc_of% cancel]

/-- Naturality of path evaluation includes both the semantic base functor and
the comparison from the witnessed rule presentation. -/
theorem generalPathMap_evaluate (F : E ⥤ ChangeGroupoid C) (F' : E' ⥤ ChangeGroupoid C')
    (B : C ⥤ C') (L : E ⥤ E') (η : L ⋙ F' ≅ F ⋙ mapChanges B) (n : ℕ) :
    Nonempty (generalPathMap F F' B L η n ⋙ generalPathEvaluate F' n ≅
      generalPathEvaluate F n ⋙ mapChanges B) := by
  refine ⟨NatIso.ofComponents (fun x => Core.isoMk (Arrow.isoMk (Iso.refl _) (Iso.refl _) ?_)) ?_⟩
  · let D : ComposableArrows C' n := (generalPathDiagram F' n).obj ((generalPathMap F F' B L η n).obj x)
    let D' : ComposableArrows C' n := ((generalPathDiagram F n).obj x) ⋙ B
    let compare : D ≅ D' := ComposableArrows.isoMk (fun _ => Iso.refl _) (by
      intro i hi
      let y := (generalPathMap F F' B L η n).obj x
      change pathInterval y i (i + 1) (by omega) hi ≫ 𝟙 _ =
        𝟙 _ ≫ B.map (pathInterval x i (i + 1) (by omega) hi)
      rw [Category.comp_id, Category.id_comp, pathInterval_succ y i hi, pathInterval_succ x i hi]
      exact pathMap_adjacent F F' B L η n x ⟨i, hi⟩)
    exact (compare.hom.naturality (homOfLE (show (0 : Fin (n + 1)) ≤ Fin.last n by simp))).symm
  · intro x y f
    apply Core.hom_ext
    apply Arrow.hom_ext <;> simp [generalPathMap, generalPathEvaluate, generalPathDiagram, diagramLongArrow, mapChanges]

/-- The actual coefficient/declaration map transports every external fixed
identification, allowing the fixed objects themselves to move by specified isomorphisms. -/
def generalFixedPathMap (F : E ⥤ ChangeGroupoid C) (F' : E' ⥤ ChangeGroupoid C')
    (B : C ⥤ C') (L : E ⥤ E') (η : L ⋙ F' ≅ F ⋙ mapChanges B) (n : ℕ)
    {I : Type i} (position : I → Fin (n + 1)) (fixed : I → C) (fixed' : I → C')
    (δ : ∀ j, B.obj (fixed j) ≅ fixed' j) :
    GeneralFixedPath F n position fixed ⥤ GeneralFixedPath F' n position fixed' :=
  endpointFiberMap (generalPathMap F F' B L η n)
    (((whiskeringRight (Discrete I) C C').obj B).core)
    (NatIso.ofComponents (fun x => Core.isoMk (Discrete.natIso (fun j => Iso.refl _))) (by
      intro x y f
      apply Core.hom_ext
      apply NatTrans.ext
      funext j
      change B.map (f.vertex (position j.as)).iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ B.map (f.vertex (position j.as)).iso.hom
      simp))
    _ _ (Core.isoMk (Discrete.natIso (fun j => δ j.as)))

/-- Fixed coefficient transport reads the actual transported alpha, including
its comparison with the new external fixed object. -/
theorem generalFixedPathMap_identification (F : E ⥤ ChangeGroupoid C) (F' : E' ⥤ ChangeGroupoid C')
    (B : C ⥤ C') (L : E ⥤ E') (η : L ⋙ F' ≅ F ⋙ mapChanges B) (n : ℕ)
    {I : Type i} (position : I → Fin (n + 1)) (fixed : I → C) (fixed' : I → C')
    (δ : ∀ j, B.obj (fixed j) ≅ fixed' j) (x : GeneralFixedPath F n position fixed) (j : I) :
    generalFixedIdentification ((generalFixedPathMap F F' B L η n position fixed fixed' δ).obj x) j =
      B.mapIso (generalFixedIdentification x j) ≪≫ δ j := by
  apply Iso.ext
  change 𝟙 _ ≫ B.map (generalFixedIdentification x j).hom ≫ (δ j).hom = _
  simp

/-- Composite-arrow naturality now holds on the actual fixed-identification
families, and retains the specified comparison at every chosen stage. -/
theorem generalFixedPathMap_evaluate (F : E ⥤ ChangeGroupoid C) (F' : E' ⥤ ChangeGroupoid C')
    (B : C ⥤ C') (L : E ⥤ E') (η : L ⋙ F' ≅ F ⋙ mapChanges B) (n : ℕ)
    {I : Type i} (position : I → Fin (n + 1)) (fixed : I → C) (fixed' : I → C')
    (δ : ∀ j, B.obj (fixed j) ≅ fixed' j) :
    Nonempty (generalFixedPathMap F F' B L η n position fixed fixed' δ ⋙
      generalFixedPathEvaluate F' n position fixed' ≅
        generalFixedPathEvaluate F n position fixed ⋙ mapChanges B) := by
  obtain ⟨comparison⟩ := generalPathMap_evaluate F F' B L η n
  exact ⟨isoWhiskerLeft (generalFixedPathForget F n position fixed) comparison⟩

/-- Identification-dependent evaluation conditions transport by their actual
natural square after fixed identifications have been transported. -/
def generalFixedEvaluatedPathMap (F : E ⥤ ChangeGroupoid C) (F' : E' ⥤ ChangeGroupoid C')
    (B : C ⥤ C') (L : E ⥤ E') (η : L ⋙ F' ≅ F ⋙ mapChanges B) (n : ℕ)
    {I : Type i} (position : I → Fin (n + 1)) (fixed : I → C) (fixed' : I → C')
    (δ : ∀ j, B.obj (fixed j) ≅ fixed' j) {Value : Type v} {Value' : Type v'}
    (evaluation : GeneralFixedPath F n position fixed ⥤ Discrete Value)
    (evaluation' : GeneralFixedPath F' n position fixed' ⥤ Discrete Value')
    (allowed : Set Value) (allowed' : Set Value') (q : Value → Value')
    (hq : ∀ x, x ∈ allowed → q x ∈ allowed')
    (natural : generalFixedPathMap F F' B L η n position fixed fixed' δ ⋙ evaluation' ≅
      evaluation ⋙ Discrete.functor (fun x => Discrete.mk (q x))) :
    GeneralFixedEvaluatedPath F n position fixed evaluation allowed ⥤
      GeneralFixedEvaluatedPath F' n position fixed' evaluation' allowed' :=
  pullbackMap (generalFixedPathMap F F' B L η n position fixed fixed' δ)
    (Discrete.functor (fun x => Discrete.mk (q x)))
    (Discrete.functor (fun x : allowed => Discrete.mk (⟨q x.val, hq x.val x.property⟩ : allowed')))
    natural (Iso.refl _)

end SHIGURE.ConstrainedChanges
