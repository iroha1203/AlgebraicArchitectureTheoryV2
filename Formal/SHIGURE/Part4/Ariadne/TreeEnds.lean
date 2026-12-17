import Formal.SHIGURE.Part4.Ariadne.LevelData

/-! # Leaf and root charts in Theorem 11.7, stage 4 -/

namespace SHIGURE.Ariadne.Tree
open CategoryTheory Quiver Partition
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V} {J : Type l}

/-- Identify a region by checking inclusion in both directions on all four degrees. -/
private theorem region_eq (U : J → Closed K) (A : Set J) (W : Closed K)
    (sub : ∀ x : A, (U x.val).Sub W) (sup : W.Sub (region U A)) : region U A = W := by
  have h := (Closed.union_sub (fun x : A => U x.val) W).mpr sub
  exact Closed.ext (Set.Subset.antisymm h.1 sup.1)
    (Set.Subset.antisymm h.2.1 sup.2.1)
    (Set.Subset.antisymm h.2.2.1 sup.2.2.1)
    (Set.Subset.antisymm h.2.2.2 sup.2.2.2)

/-- A leaf region retains exactly the cells of its original member. -/
private theorem region_singleton (U : J → Closed K) (i : J) : region U {i} = U i := by
  apply region_eq
  · intro x
    have hx : x.val = i := x.property
    rw [hx]
    exact Closed.Sub.refl _
  · exact Closed.sub_union (fun x : ({i} : Set J) => U x.val) ⟨i, rfl⟩

/-- At the root every original member contributes its cells to the union. -/
private theorem region_univ (U : J → Closed K) : region U Set.univ = Closed.union U := by
  apply region_eq
  · exact fun x => Closed.sub_union U x.val
  · apply (Closed.union_sub U _).mpr
    exact fun i => Closed.sub_union (fun x : (Set.univ : Set J) => U x.val) ⟨i, trivial⟩

/-- No occurrence of an edge is external to the family of all leaves. -/
private theorem external_univ (U : J → Closed K) : external U Set.univ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨i, hi, _⟩ := (mem_external_iff U Set.univ d).mp hd
  exact hi (Set.mem_univ i)

variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K)

/-- In Theorem 11.7 the initial level gives the original local charts of (11.8),
including the occurrences shared with all other members. -/
theorem leaves :
    Level.nodes k lin L H e fin U id = Assembly.members k lin L H e fin U := by
  funext i
  change Assembly.generate k lin L H e fin (region U {i}) (external U {i}) =
    Assembly.generate k lin L H e fin (U i) (external U {i})
  rw [region_singleton]

/-- The terminal level of Theorem 11.7 generates the chart for the whole
presentation, for a single root in any universe of node indices. -/
theorem root_of_subsingleton (h : Closed.Covers U) {I : Type*} [Subsingleton I]
    (σ : J → I) (i : I) :
    Level.nodes k lin L H e fin U σ i =
      Assembly.generate k lin L H e fin (Closed.whole K) ∅ := by
  have allLeaves : {x | σ x = i} = Set.univ :=
    Set.eq_univ_of_forall fun x => Subsingleton.elim (σ x) i
  change Assembly.generate k lin L H e fin (region U {x | σ x = i})
    (external U {x | σ x = i}) = _
  rw [allLeaves, region_univ, (Closed.covers_iff U).mp h, external_univ]

/-- The root chart of Theorem 11.7 for the constant map to `Unit`. -/
theorem root (h : Closed.Covers U) :
    Level.nodes k lin L H e fin U (fun _ : J => ()) () =
      Assembly.generate k lin L H e fin (Closed.whole K) ∅ :=
  root_of_subsingleton k lin L H e fin U h (fun _ : J => ()) ()

end SHIGURE.Ariadne.Tree
