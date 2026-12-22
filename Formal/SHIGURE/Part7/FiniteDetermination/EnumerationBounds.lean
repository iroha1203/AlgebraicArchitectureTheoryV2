import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationTables
import Formal.SHIGURE.Part1.Chapter2Examples
import Formal.SHIGURE.Part3.ConstrainedChanges.GeneralChangePaths
import Mathlib.SetTheory.Cardinal.Finite

/-! # Unbounded carriers and paths after Theorem 23.2

The unrestricted unary theory has a finite model of every cardinality.
Even keeping just its one-point model and a single identity loop, its
genuine fixed paths of different lengths cannot be put on one finite list.

## Implementation notes

The two failures of unrestricted enumeration in §23.1 are detected by numerical
invariants, the cardinality of a carrier and the length of a path. Counting distinct
vertices would miss the second obstruction, since the same loop may occur arbitrarily
many times.
-/

namespace SHIGURE.FiniteDetermination.Search.Bounds

open CategoryTheory Chapter2.IdempotentSwap Observation SemanticChanges ConstrainedChanges

/-- Apply infinitude of the natural numbers to the finite list of numerical invariants. -/
private theorem missing (l : List ℕ) : ∃ n, n ∉ l := by
  by_contra! h
  apply (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  exact l.toFinset.finite_toSet.subset fun n _ => List.mem_toFinset.mpr (h n)

/-- An actual unrestricted model with the identity operation on the prescribed carrier. -/
def model (n : ℕ) : Model unrestricted :=
  ⟨{ carrier := fun _ => Fin n
     total := fun _ x => x .here
     relation := fun r => nomatch r
     partialDomain := fun p => nomatch p
     partialValue := fun p => nomatch p
     quantity := fun q => nomatch q },fun n => nomatch n⟩

/-- Read off the cardinality of the sole sort. -/
noncomputable def size (m : Model unrestricted) : ℕ := Nat.card (m.obj.carrier ())

/-- Even the empty carrier is included. -/
theorem size_model (n : ℕ) : size (model n) = n := by
  change Nat.card (Fin n) = n
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Renaming all states by any model isomorphism preserves this size. -/
theorem size_eq {x y : Model unrestricted} (e : x ≅ y) : size x = size y :=
  Nat.card_congr (Structure.isoComponent (unrestricted.modelProperty.ι.mapIso e) ())

/-- There is no finite exhaustive traversal, even up to arbitrary renaming of carriers. -/
theorem missing_carrier (l : List (Model unrestricted)) :
    ∃ n, ∀ m ∈ l, IsEmpty (model n ≅ m) := by
  obtain ⟨n,h⟩ := missing (l.map size)
  refine ⟨n,fun m hm => ⟨fun e => h (List.mem_map.mpr ⟨m,hm,?_⟩)⟩⟩
  exact (size_eq e).symm.trans (size_model n)

/-- Retain just the one-point model as both endpoints of every step. -/
noncomputable def point := TotalModel.ofModel unrestricted (model 1)

/-- The entire finite set of allowed steps consists of one loop. -/
def steps : Enumeration (Discrete Unit) :=
  ⟨[⟨()⟩],fun x => by rcases x with ⟨⟨⟩⟩; exact .head _⟩

/-- The one allowed change is the identity on that actual model. -/
noncomputable def loop : Discrete Unit ⥤ ChangeGroupoid TotalModel.{0} :=
  (CategoryTheory.Functor.const _).obj (change _ (𝟙 point))

/-- The two anchor positions are specified separately, even when the length is zero. -/
def positions (n : ℕ) (b : Bool) : Fin (n+1) :=
  if b then Fin.last n else 0

/-- Paths in the actual fixed-path groupoid of Section 8.4. -/
noncomputable abbrev PathsAt (n : ℕ) :=
  GeneralFixedPath loop n (positions n) (fun _ => point)

/-- At every length the same loop, with identity identifications, supplies a valid path. -/
noncomputable def repeatLoop (n : ℕ) : PathsAt n :=
  generalFixedPathObj loop n _ _
    { vertex := fun _ => ⟨point⟩
      edge := fun _ => ⟨()⟩
      sourceIso := fun _ => Iso.refl _
      targetIso := fun _ => Iso.refl _ }
    (fun _ => Iso.refl _)

/-- The unrestricted search space retains the length of each finite path. -/
noncomputable abbrev Paths := Σ n, PathsAt n

/-- Retaining one path at each length gives an infinite family of distinct records. -/
theorem paths_injective :
    Function.Injective (fun n : ℕ => (⟨n,repeatLoop n⟩ : Paths)) :=
  fun _ _ h => congrArg Sigma.fst h

/-- A candidate list of arbitrary finite paths misses an actual path, indeed a whole length. -/
theorem missing_length (l : List Paths) :
    ∃ n, (⟨n,repeatLoop n⟩ : Paths) ∉ l ∧ ∀ p ∈ l, p.1 ≠ n := by
  obtain ⟨n,h⟩ := missing (l.map Sigma.fst)
  exact ⟨n,fun hp => h (List.mem_map_of_mem hp),
    fun p hp eq => h (List.mem_map.mpr ⟨p,hp,eq⟩)⟩

end SHIGURE.FiniteDetermination.Search.Bounds
