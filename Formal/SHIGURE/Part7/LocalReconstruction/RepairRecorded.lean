import Formal.SHIGURE.Part7.LocalReconstruction.RepairScopeInclusion

/-! # Recorded presentations and arbitrary fixed identifications in Theorem 22.5

## Implementation notes

Reading the displayed edge functions requires changing both origins.
Test the resulting graphs against the transported pinning conditions.
The converse derives a solution of the original equation by subtracting
the recorded differential, and works without choosing a distinguished
solution of that equation. The same strategy recovers every comparison
between two different records. The displayed and original graphs then
agree with the two components of the actual diagram in Proposition 11.5a.
-/

namespace SHIGURE.Reconstruction.RepairRule

open CategoryTheory Quiver SHIGURE.Ariadne ActionData ActionRule

attribute [local instance] ActionRule.output

universe u v w t i j m n s r l o d

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

noncomputable section

namespace Table

/-- Record every shift of the origins in the full space of vertex cochains. -/
abbrev Marked (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :=
  Table H L S R.A

/-- Choose the identity chart on the projection kernels at all vertices. -/
def recorded (A : Marked H L S) : Carried.Recorded H L S :=
  change (Equiv.refl R.C0) A

/-- Comparison in the actual conditional family retaining the two shift labels. -/
def recordedHom {A B : Marked H L S} (f : A ⟶ B) : recorded A ⟶ recorded B :=
  changeHomEquiv (Equiv.refl R.C0) A B f

/-- The actual graph after change of presentation, on all inputs. -/
def displayed (A : Marked H L S) : EdgeTable R :=
  MapTable.read (Carried.displayed (recorded A))

/-- The displayed comparison keeps the entire graph at each vertex. -/
def gamma {A B : Marked H L S} (f : A ⟶ B) : MapTable R.A R.A :=
  MapTable.read (Carried.gamma (recordedHom f))

/-- The displayed graph preserves every value, including those on forbidden edges. -/
theorem displayed_apply (A : Marked H L S) (e : Edge V) (b : R.A e.1) :
    (displayed A).apply e b =
      A.ops.apply e (b - A.tags.value e.1) + A.tags.value e.2.1 := by
  unfold displayed
  rw [MapTable.apply_read]
  rfl

/-- The primitive comparison after changing both origins. -/
theorem gamma_apply {A B : Marked H L S} (f : A ⟶ B) (x : V) (b : R.A x) :
    (gamma f).apply x b = f.graph.apply x (b - A.tags.value x) + B.tags.value x := by
  unfold gamma
  rw [MapTable.apply_read]
  rfl

/-- The displayed edge coordinate is the original coordinate plus the coboundary. -/
theorem displayed_zero (A : Marked H L S) :
    ActionData.read R (displayed A).apply = A.valid.solution.h.val + R.d0 A.tags.value := by
  funext e
  exact (show (displayed A).apply e 0 = Carried.displayed (recorded A) e 0 by
    unfold displayed
    rw [MapTable.apply_read]).trans (congrFun (Carried.read_displayed (recorded A)) e)

/-- The proper pinning condition on the displayed forbidden edges. -/
theorem displayed_forbidden (A : Marked H L S) (e : L.Candidate) (he : e ∉ S) :
    (displayed A).apply e.val 0 = R.d0 A.tags.value e.val := by
  unfold displayed
  rw [MapTable.apply_read]
  exact Carried.forbidden (recorded A) e he

/-- Subtracting the stored differential recovers the full undistorted operation graph. -/
theorem displayed_restore (A : Marked H L S) :
    MapTable.read (affine R (ActionData.read R (displayed A).apply - R.d0 A.tags.value)) =
      A.ops := by
  rw [displayed_zero, add_sub_cancel_right, A.valid.restore, MapTable.read_apply]

/-- Distinct records stay distinct in the display as long as the shift tables are kept. -/
theorem displayed_ext {A B : Marked H L S} (he : displayed A = displayed B)
    (ht : A.tags = B.tags) : A = B := by
  refine Table.ext ?_ ht
  calc
    A.ops = _ := (displayed_restore A).symm
    _ = B.ops := by rw [he, ht, displayed_restore]

/-- The transported graph tests characterize the possible readings. This includes the
converse for an arbitrary displayed operation graph and an arbitrary vertex change. -/
theorem displayed_iff (H : Frame K R) (L : Layout K) (S : Set L.Candidate)
    (g : EdgeTable R) (t : Tables R.A) :
    (∃ A : Marked H L S, displayed A = g ∧ A.tags = t) ↔
      (regular (R := R) g.apply).Equivariant ∧
      (regular (R := R) g.apply).Laws H ∧
      (∀ e ∈ L.P.edges, g.apply e 0 = R.d0 t.value e) ∧
      (∀ e : L.Candidate, e ∉ S → g.apply e.val 0 = R.d0 t.value e.val) := by
  constructor
  · rintro ⟨A, rfl, rfl⟩
    have he : (displayed A).apply = Carried.displayed (recorded A) := by
      funext e b
      unfold displayed
      rw [MapTable.apply_read]
    refine ⟨he.symm ▸ Carried.displayed_equivariant (recorded A),
      he.symm ▸ Carried.displayed_laws (recorded A), ?_, displayed_forbidden A⟩
    intro e h
    rw [he]
    exact (Carried.forbidden_iff (recorded A) e).mpr
      ((A.valid.pinned.1 e h 0).trans (map_zero _))
  · rintro ⟨he, hl, hp, hf⟩
    let h := ActionData.read R g.apply - R.d0 t.value
    have hm : h ∈ L.C1 R S := by
      refine ⟨?_, fun e he => sub_eq_zero.mpr (hf e he)⟩
      change L.P.cut1 R h = 0
      exact funext fun e => sub_eq_zero.mpr (hp e.val e.property)
    have hd : R.d1 K h = -H.delta := by
      unfold h
      rw [map_sub, H.d1_d0, sub_zero]
      exact (laws_iff H _ he).mp hl
    let s : Solution H L S := ⟨⟨h, hm⟩, hd⟩
    let A := (solutionEquiv H L S R.A).symm (s, t)
    have hs : A.valid.solution = s :=
      congrArg Prod.fst ((solutionEquiv H L S R.A).apply_symm_apply (s, t))
    have ht : A.tags = t := rfl
    refine ⟨A, ?_, ht⟩
    have ha : Carried.displayed (recorded A) =
        affine R (A.valid.solution.h.val + R.d0 A.tags.value) :=
      Carried.displayed_eq_affine (recorded A)
    unfold displayed
    rw [ha, hs, ht]
    change MapTable.read (affine R (ActionData.read R g.apply - R.d0 t.value + R.d0 t.value)) = g
    rw [sub_add_cancel, affine_read R _ he, MapTable.read_apply]

/-- The displayed comparison at zero uses precisely the shifts of both endpoints. -/
theorem gamma_zero {A B : Marked H L S} (f : A ⟶ B) (x : V) :
    (gamma f).apply x 0 = B.tags.value x + f.graph.apply x 0 - A.tags.value x := by
  unfold gamma
  rw [MapTable.apply_read]
  exact Carried.gamma_zero (recordedHom f) x

/-- The original translation is recovered at all vertices. -/
theorem gamma_restore {A B : Marked H L S} (f : A ⟶ B) (x : V) :
    (gamma f).apply x 0 - B.tags.value x + A.tags.value x = f.graph.apply x 0 := by
  unfold gamma
  rw [MapTable.apply_read]
  exact (Carried.recover_offset (recordedHom f) x).symm

/-- The recovered comparison has zero differential at every forbidden edge. -/
theorem gamma_forbidden {A B : Marked H L S} (f : A ⟶ B)
    (e : L.Candidate) (he : e ∉ S) :
    R.d0 (fun x => (gamma f).apply x 0 - B.tags.value x + A.tags.value x) e.val = 0 := by
  rw [funext (gamma_restore f)]
  exact (translation_conditions f).2.2 e he

/-- The displayed fixed identification is the negative of the vertex shift. -/
theorem gamma_fixed {A B : Marked H L S} (f : A ⟶ B) (x : L.P.Point) :
    -B.tags.value x.val + (gamma f).apply x.val 0 = -A.tags.value x.val := by
  unfold gamma
  rw [MapTable.apply_read]
  exact Carried.gamma_fixed (recordedHom f) x

/-- No two comparisons merge under change of presentation. -/
theorem gamma_injective (A B : Marked H L S) :
    Function.Injective (fun f : A ⟶ B => gamma f) := by
  intro f g h
  change gamma f = gamma g at h
  apply Hom.ext_zero
  intro x
  rw [← gamma_restore, ← gamma_restore g, h]

/-- Completeness on every displayed hom. The square and the transported fixed test
are imposed before constructing a comparison of the original endpoints. -/
theorem gamma_iff (A B : Marked H L S) (g : MapTable R.A R.A) :
    (∃ f : A ⟶ B, gamma f = g) ↔
      (∀ x u b, g.apply x (u + b) = u + g.apply x b) ∧
      (∀ (e : Edge V) b, g.apply e.2.1 ((displayed A).apply e b) =
        (displayed B).apply e (g.apply e.1 b)) ∧
      (∀ x : L.P.Point, -B.tags.value x.val + g.apply x.val 0 = -A.tags.value x.val) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨?_, ?_, gamma_fixed f⟩
    · intro x u b
      rw [gamma_apply, gamma_apply, add_sub_assoc, f.equivariant, add_assoc]
    · intro e b
      rw [gamma_apply, displayed_apply, displayed_apply, gamma_apply, add_sub_cancel_right,
        add_sub_cancel_right, f.square]
  · rintro ⟨he, hs, hp⟩
    let m : RegularMap R A.ops.apply B.ops.apply := {
      app := fun x b => g.apply x (b + A.tags.value x) - B.tags.value x
      equivariant := by
        intro x u b
        rw [add_assoc, he, add_sub_assoc]
      square := by
        intro e b
        have h := hs e (b + A.tags.value e.1)
        rw [displayed_apply, displayed_apply, add_sub_cancel_right] at h
        exact sub_eq_iff_eq_add.mpr h
    }
    have hm : m.Pointed L := by
      intro x hx
      have h : -B.tags.value x + g.apply x 0 = -A.tags.value x := hp ⟨x, hx⟩
      have e : g.apply x 0 = B.tags.value x + (-A.tags.value x) := by
        rw [← h, add_neg_cancel_left]
      change g.apply x (0 + A.tags.value x) - B.tags.value x = 0
      rw [zero_add, ← add_zero (A.tags.value x), he, e, add_left_comm,
        add_neg_cancel, add_zero, sub_self]
    refine ⟨Hom.ofMap m hm, MapTable.ext ?_⟩
    intro x b
    rw [gamma_apply]
    change (MapTable.read m.app).apply x (b - A.tags.value x) + B.tags.value x = g.apply x b
    rw [MapTable.apply_read]
    change g.apply x (b - A.tags.value x + A.tags.value x) - B.tags.value x +
      B.tags.value x = g.apply x b
    rw [sub_add_cancel, sub_add_cancel]

/-- All triples of actual diagrams with their general fixed identifications are recovered. -/
def movedEquivalence (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Marked H L S ≌ Moved H L S :=
  (familyEquivalence (Equiv.refl R.C0) H L S).trans (Carried.tripleEquivalence H L S)

/-- The displayed value at zero is exactly the correction on the physical diagram. -/
theorem moved_edge (A : Marked H L S) (e : Edge V) :
    ((movedEquivalence H L S).functor.obj A).shownDiagram.data.op e =
      R.base e ≫ R.act ((displayed A).apply e 0) := by
  unfold displayed
  rw [MapTable.apply_read]
  exact Carried.displayed_edge (recorded A) e

/-- The actual inverse change on the fixed vertices has parameter `-t`. -/
theorem moved_fixed (A : Marked H L S) (h : L.P.Fixed H) (x : L.P.Point) :
    (((movedEquivalence H L S).functor.obj A).identification h).hom.app
        (Shape.vertex L.P.skeleton x) = R.act (-A.tags.value x.val) :=
  Carried.alpha_app H L S (recorded A) h x

/-- Both halves of every reidentification have exactly the recovered components. -/
theorem moved_hom {A B : Marked H L S} (f : A ⟶ B) (x : V) :
    ((movedEquivalence H L S).functor.map f).beta.app x = R.vertical (f.graph.apply x 0) ∧
    ((movedEquivalence H L S).functor.map f).gamma.hom.app (Shape.vertex K x) =
      R.act ((gamma f).apply x 0) := by
  refine ⟨rfl, ?_⟩
  unfold gamma
  rw [MapTable.apply_read]
  exact Carried.gamma_app (recordedHom f) x

/-- Permission enlargement does not change the displayed operation or any origin. -/
theorem enlarge_displayed (i : S ⊆ T) (A : Marked H L S) :
    displayed ((enlarge H R.A i).obj A) = displayed A ∧
    ((enlarge H R.A i).obj A).tags = A.tags := ⟨rfl, rfl⟩

/-- Permission enlargement does not change any displayed comparison component. -/
theorem enlarge_gamma (i : S ⊆ T) {A B : Marked H L S} (f : A ⟶ B) :
    gamma ((enlarge H R.A i).map f) = gamma f := rfl

/-- Permission enlargement on arbitrary physical triples keeps the shown diagram and
the complete identification, including the components on the fixed part. -/
def enlargeMoved (H : Frame K R) (i : S ⊆ T) : Moved H L S ⥤ Moved H L T where
  obj A := {
    original := (repairInclusion L H i).obj A.original
    shownDiagram := A.shownDiagram
    changeIso := A.changeIso
    vertical := A.vertical
  }
  map f := {
    beta := (repairInclusion L H i).map f.beta
    gamma := f.gamma
    square := f.square
  }
  map_id _ := MovedHom.ext rfl
  map_comp _ _ := MovedHom.ext rfl

/-- The comparison with all general fixed identifications commutes with inclusion on both
objects and morphisms of the actual triple groupoid. -/
theorem enlarge_moved (H : Frame K R) (i : S ⊆ T) :
    enlarge H R.A i ⋙ (movedEquivalence H L T).functor =
      (movedEquivalence H L S).functor ⋙ enlargeMoved H i := rfl

end Table

end

end SHIGURE.Reconstruction.RepairRule
