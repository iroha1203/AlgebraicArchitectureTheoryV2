import Formal.SHIGURE.Part4.DeformationsObstructions.LoopPermutation
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopTriangle
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleData

/-! # A nonabelian intersection diagram for Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test
open SHIGURE.Banded.Test

/-- Four coinciding patches with S₃ as automorphism group, and the
same restriction on all representatives. -/
def permutations : Diagram.{0,0,0,0,0} repeated where
  G := Unit
  Obj _ := SingleObj (Equiv.Perm (Fin 3))
  obj _ := base
  cut := fun {_ _} _ {_ _} f => f
  cut_id _ _ := rfl
  cut_comp := fun {_ _} _ {_ _ _} _ _ => rfl
  cut_self _ := rfl
  cut_cut := fun {_ _ _} _ _ {_ _} _ => rfl

/-- The group sheaf on the first member uses the actual automorphisms. -/
def exampleSheaf : Sheaf (⊥ : GrothendieckTopology (Within (piece repeated 0))) GrpCat.{0} :=
  (system permutations (here 0 le_rfl)).automorphisms _ (Presheaf.isSheaf_bot _)

/-- The transposition as a transition on every ascending edge. -/
def swaps : Transitions permutations := fun _ => first

/-- Even a constant choice on the ascending edges can have nontrivial
loop on the triple indexed by 0,1,2. -/
theorem nontrivial (A : Region repeated) :
    around swaps (inside A 0) (inside A 1) (inside A 2) ≠ 1 := by
  rw [around,ne_eq,defect_one,Transitions.entry_of_lt _ _ _ (by decide),
    Transitions.entry_of_lt _ _ _ (by decide),Transitions.entry_of_lt _ _ _ (by decide)]
  intro h
  change first ≫ first = first at h
  have e := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
  exact (by decide : (0 : Fin 3) ≠ 1) e

/-- Three full pieces and a proper nonempty fourth piece. -/
private def nested (i : Fin 4) : Set Bool :=
  if i = 3 then {true} else Set.univ

/-- Strict restriction forgets a permutation. It is functorial because
an inclusion with equal endpoints has no strict intermediate step. -/
private def shrinking : Diagram.{0,0,0,0,0} nested := by
  classical
  exact {
    G := Unit
    Obj := fun _ => SingleObj (Equiv.Perm (Fin 3))
    obj := fun _ => base
    cut := fun {A B} _ {_ _} f => if B ≤ A then f else 𝟙 base
    cut_id := by intros; simp
    cut_comp := by intros; split <;> simp
    cut_self := by intros; simp
    cut_cut := by
      intro A B C h k i j f
      by_cases e : C ≤ A
      · rw [if_pos (e.trans h),if_pos (k.trans e),if_pos e]
      · rw [if_neg e]
        split_ifs with p q
        · exact (e (q.trans p)).elim
        all_goals rfl }

/-- All ascending edges carry the first transposition. -/
private def transpositions : Transitions shrinking := fun _ => first

/-- A nonidentity loop becomes the identity on a strictly smaller
nonempty common domain. -/
theorem strict_restriction :
    ∃ (A B : Region nested) (h : B < A)
      (a : A ≤ piece nested 0) (b : A ≤ piece nested 1) (c : A ≤ piece nested 2),
      B.val.Nonempty ∧ around transpositions a b c ≠ 1 ∧
      around transpositions (h.le.trans a) (h.le.trans b) (h.le.trans c) = 1 := by
  classical
  let A := piece nested 0
  let B := piece nested 3
  have top (D : Region nested) : D ≤ A := Set.subset_univ _
  have h : B < A := lt_of_le_not_ge (top B) (fun e => by
    have bad : false ∈ nested 3 := e (show false ∈ nested 0 by simp [nested])
    simp [nested] at bad)
  have b : A ≤ piece nested 1 := Set.subset_univ _
  have c : A ≤ piece nested 2 := Set.subset_univ _
  refine ⟨A,B,h,le_rfl,b,c,⟨true,show true ∈ nested 3 by simp [nested]⟩,?_,?_⟩
  · have link {i j : Fin 4} (hi : A ≤ piece nested i) (hj : A ≤ piece nested j)
        (hij : i < j) : transpositions.entry hi hj = first := by
      rw [Transitions.entry_of_lt _ _ _ hij]
      exact if_pos (top _)
    rw [around,ne_eq,defect_one,link _ _ (by decide),link _ _ (by decide),
      link _ _ (by decide)]
    intro e
    exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun f : Equiv.Perm (Fin 3) => f 0) e)
  · rw [← cut_around transpositions h.le (top A) b c]
    apply Aut.ext
    rw [restrict_hom]
    exact if_neg h.not_ge

end Test

end SHIGURE.Banded.Loop
