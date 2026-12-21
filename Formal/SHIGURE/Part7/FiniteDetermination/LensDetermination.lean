import Formal.SHIGURE.Part7.FiniteDetermination.GraphFiniteDetermination
import Formal.SHIGURE.Part7.LocalReconstruction.LensReconstruction

/-! # One complete fiber determines a view-preserving lens change (Theorem 23.1)

## Implementation notes

Work with the isomorphisms of the Part 1 lens category. A state
permutation preserving only the first projection can still vary with
the view, so the second lens square is needed. The restriction to
the complement is compared with the real state map at the reference view.
-/

universe u v

namespace SHIGURE.FiniteDetermination.LensChange

open CategoryTheory

/-- The visible permutation is specified before reading the hidden change. -/
abbrev Over (L : Lens.{u}) (σ : Equiv.Perm L.View) := {f : L ≅ L // f.hom.view = σ}

/-- The corollary of Theorem 23.1 fixes the view component pointwise. -/
abbrev Vertical (L : Lens.{u}) := Over L (Equiv.refl _)

section Test

open Lens.BooleanExample

/-- A nonidentity change of the product lens satisfying both squares. -/
def flip : Vertical lens :=
  ⟨{ hom := flipComplement
     inv := flipComplement
     hom_inv_id := Lens.hom_ext (fun x => by
       change (x.1, !!x.2) = x
       rw [Bool.not_not]
       cases x; rfl) (fun _ => rfl)
     inv_hom_id := Lens.hom_ext (fun x => by
       change (x.1, !!x.2) = x
       rw [Bool.not_not]
       cases x; rfl) (fun _ => rfl) }, rfl⟩

/-- A whole-row change acts on the underlying tables. Preserving only the observed coordinate
allows a state function which fails to extend to any lens arrow. -/
theorem example_pair :
    (Reconstruction.LensTables.homEquiv _ _ flip.val.hom).table.apply .source (false, false) =
      (false, true) ∧
    ¬ ∃ f : Vertical lens, f.val.hom.state = readOnlyState :=
  ⟨(Reconstruction.LensTables.map_components flip.val.hom).1 _,
    fun ⟨f, h⟩ => readOnly_no_hom ⟨f.val.hom, h, f.property⟩⟩

end Test

variable {L : Lens.{u}} (v₀ : L.View)

/-- Use the actual inverse arrow for the backwards permutation. -/
def row {σ : Equiv.Perm L.View} (f : Over L σ) : Equiv.Perm (L.Complement v₀) where
  toFun := Lens.complementMap f.val.hom v₀ v₀
  invFun := Lens.complementMap f.val.inv v₀ v₀
  left_inv c := by
    have h := Lens.complementMap_comp f.val.hom f.val.inv v₀ v₀ v₀
    rw [f.val.hom_inv_id, Lens.complementMap_id] at h
    exact congrFun h.symm c
  right_inv c := by
    have h := Lens.complementMap_comp f.val.inv f.val.hom v₀ v₀ v₀
    rw [f.val.inv_hom_id, Lens.complementMap_id] at h
    exact congrFun h.symm c

/-- The read operation needs only the state values on the reference fiber. -/
theorem row_state (f : Vertical L) (c : L.Complement v₀) :
    (row v₀ f c).val = f.val.hom.state c.val := by
  change L.put (f.val.hom.state c.val) v₀ = _
  have h : L.get (f.val.hom.state c.val) = v₀ := by
    rw [f.val.hom.get_comm, f.property, Equiv.refl_apply, c.property]
  exact (congrArg (L.put _) h.symm).trans (L.put_get _)

/-- A permutation in one fiber extends over all views, with both lens squares. -/
def extend (σ : Equiv.Perm L.View) (p : Equiv.Perm (L.Complement v₀)) : Over L σ :=
  ⟨{ hom := (Lens.homEquiv v₀ v₀).symm (σ, p)
     inv := (Lens.homEquiv v₀ v₀).symm (σ.symm, p.symm)
     hom_inv_id := by
       apply (Lens.homEquiv v₀ v₀).injective
       rw [Lens.homEquiv_comp _ _ v₀ v₀ v₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
         Lens.homEquiv_id]
       exact Prod.ext (funext σ.symm_apply_apply) (funext p.symm_apply_apply)
     inv_hom_id := by
       apply (Lens.homEquiv v₀ v₀).injective
       rw [Lens.homEquiv_comp _ _ v₀ v₀ v₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
         Lens.homEquiv_id]
       exact Prod.ext (funext σ.apply_symm_apply) (funext p.apply_symm_apply) }, rfl⟩

/-- Reading a single entire row gives a bijection, even when the fiber is empty. -/
def rowEquiv (σ : Equiv.Perm L.View) : Over L σ ≃ Equiv.Perm (L.Complement v₀) where
  toFun := row v₀
  invFun := extend v₀ σ
  left_inv f := by
    apply Subtype.ext
    apply Iso.ext
    apply (Lens.homEquiv v₀ v₀).injective
    exact ((Lens.homEquiv v₀ v₀).apply_symm_apply (σ, row v₀ f)).trans
      (Prod.ext f.property.symm rfl)
  right_inv p := Equiv.ext fun c =>
    congrFun (congrArg Prod.snd ((Lens.homEquiv v₀ v₀).apply_symm_apply (σ, p))) c

/-- The unique change over the prescribed σ corresponding to a row acts by this product formula. -/
theorem state_formula {σ : Equiv.Perm L.View} (f : Over L σ) (v : L.View) (c : L.Complement v₀) :
    L.coordinates v₀ (f.val.hom.state ((L.coordinates v₀).symm (v, c))) = (σ v, row v₀ f c) := by
  rw [Lens.normalForm, f.property]
  rfl

/-- One full reading separates all lens changes, and every row is admissible. -/
theorem one_reading : Determining (fun f : Vertical L => row v₀ f) :=
  (rowEquiv v₀ (Equiv.refl _)).bijective

/-- No finite set of input states in an infinite complement suffices for separation. -/
theorem finite_samples_fail [Infinite (L.Complement v₀)] (S : Finset (L.Complement v₀)) :
    ¬ Separates (fun f : Vertical L => fun c : S => f.val.hom.state c.val.val) := by
  intro inj
  apply Graph.not_separates_samples (L.Complement v₀) S
  intro p q eq
  apply (rowEquiv v₀ (Equiv.refl _)).symm.injective
  apply inj
  funext c
  dsimp only
  rw [← row_state v₀ _ c.val, ← row_state v₀ _ c.val]
  change ((rowEquiv v₀ (Equiv.refl _)) ((rowEquiv v₀ (Equiv.refl _)).symm p) c.val).val =
    ((rowEquiv v₀ (Equiv.refl _)) ((rowEquiv v₀ (Equiv.refl _)).symm q) c.val).val
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val (congrFun eq c)

/-- For a view-preserving state map the put square holds exactly when all internal
rows agree. This test does not presume that the state map is a lens arrow. -/
theorem put_iff_independent (g : L.State → L.State) (hg : ∀ a, L.get (g a) = L.get a) :
    (∀ a w, g (L.put a w) = L.put (g a) w) ↔
      ∀ (v w : L.View) (c : L.Complement v₀),
        (L.coordinates v₀ (g (L.put c.val v))).2 = (L.coordinates v₀ (g (L.put c.val w))).2 := by
  constructor
  · intro hp v w c
    rw [hp, hp, L.coordinates_put, L.coordinates_put]
  · intro h a w
    apply (L.coordinates v₀).injective
    apply Prod.ext
    · rw [L.coordinates_get, hg, L.get_put, L.coordinates_put]
    · have e := h w (L.get a) (L.coordinates v₀ a).2
      rw [L.coordinates_complement_value, L.put_put, L.put_put, L.put_get] at e
      rw [L.coordinates_put]
      exact e

section Full

/-- For total put, each ordered pair of views is one allowed update. -/
def updates (V : Type u) : Quiver.{u} V := ⟨fun _ _ => PUnit⟩

attribute [local instance low] updates

/-- The graph of all updates has one component, witnessed by the chosen view. -/
theorem one_component :
    ∃! c : (Graph.undirected L.View).ConnectedComponent,
      c = (Graph.undirected L.View).connectedComponentMk v₀ ∧
      ∀ d : (Graph.undirected L.View).ConnectedComponent, d = c := by
  refine ⟨_, ⟨rfl, ?_⟩, fun _ h => h.1⟩
  refine SimpleGraph.ConnectedComponent.ind fun a => ?_
  by_cases h : a = v₀
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨h, Or.inl ⟨PUnit.unit⟩⟩

/-- The graph change has exactly the same state action in product coordinates. -/
def toGraph : Vertical L ≃
    Graph.Change (Graph.VisibleAut.refl L.View) (L.Complement v₀) :=
  (rowEquiv v₀ (Equiv.refl _)).trans
    { toFun := Graph.Change.const (Graph.VisibleAut.refl L.View)
      invFun := fun h => h.perm v₀
      left_inv := fun _ => Graph.Change.perm_const _ _ _
      right_inv := fun h => Graph.Change.ext_perm fun v =>
        (Graph.Change.perm_const _ _ _).trans (h.perm_edge (a := v₀) (b := v) PUnit.unit) }

/-- Identification of the two readings inside the category of protocol actions. -/
theorem graph_state (f : Vertical L) (v : L.View) (c : L.Complement v₀) :
    L.coordinates v₀ (f.val.hom.state ((L.coordinates v₀).symm (v, c))) =
      (v, (toGraph v₀ f).actionIso.hom.state v c) :=
  state_formula v₀ f v c

/-- The singleton of the chosen view determines the actual graph change. -/
theorem singleton_determines :
    Determining (Graph.read (Graph.VisibleAut.refl L.View) (L.Complement v₀) {v₀}) := by
  have base : v₀ ∈ ({v₀} : Finset L.View) := Finset.mem_singleton_self _
  constructor
  · intro f g e
    apply Graph.Change.ext_perm
    intro a
    have eq : f.perm v₀ = g.perm v₀ := congrArg (fun t => t.val ⟨v₀, base⟩) e
    exact (f.perm_edge (a := a) (b := v₀) PUnit.unit).trans
      (eq.trans (g.perm_edge (a := v₀) (b := a) PUnit.unit))
  · intro t
    refine ⟨Graph.Change.const _ (t.val ⟨v₀, base⟩), Subtype.ext (funext fun a => ?_)⟩
    have h : (⟨v₀, base⟩ : ↥({v₀} : Finset L.View)) = a :=
      Subtype.ext (Finset.mem_singleton.mp a.property).symm
    rw [Graph.read_apply, Graph.Change.perm_const, h]

end Full

/-- With only the specified update edges, read off the actual state bijections of
a protocol isomorphism. Local data only have to satisfy squares on induced edges. -/
def readProtocol [Quiver.{u} L.View] (F : Finset L.View) :=
  Graph.read (Graph.VisibleAut.refl L.View) (L.Complement v₀) F ∘
    (Graph.changeEquivActionIso (Graph.VisibleAut.refl L.View) (L.Complement v₀)).symm

/-- Every row of the restricted reading is the given protocol arrow at that vertex. -/
theorem readProtocol_state [Quiver.{u} L.View] (F : Finset L.View) (e) (v : F)
    (c : L.Complement v₀) :
    (readProtocol v₀ F e).val v c = e.hom.state v.val c := rfl

/-- The number of components controls finite determination once updates are restricted. -/
theorem restricted_criterion [Quiver.{u} L.View] [Nontrivial (L.Complement v₀)] :
    (∃ F : Finset L.View, Determining (readProtocol v₀ F)) ↔
      Finite (Graph.undirected L.View).ConnectedComponent := by
  rw [← Graph.exists_determining_iff (Graph.VisibleAut.refl L.View) (L.Complement v₀)]
  apply exists_congr
  intro F
  exact Equiv.bijective_comp _ _

end SHIGURE.FiniteDetermination.LensChange
