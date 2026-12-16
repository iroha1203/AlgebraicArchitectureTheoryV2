import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsRestriction

/-!
# Carrier isomorphisms in declaration descent (Definition 10.2)

## Implementation notes

Evaluate the overlap isomorphism on the least context of a shared sort.
This gives all three sides of a cocycle on one context without comparing
parenthesizations of intersections. Restriction then recovers the same
isomorphism on the larger scope of any primitive using the sort.
-/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U : DeclarationContext P} (K : DeclarationCover U)
  (D : Inclusion.Data (presheaf R) K.piece) (s : P.signature.SortType)

/-- Read the local model of a descent object in the original carrier category. -/
abbrev pieceModel (i : K.Index) : Model R (K.piece i) := D.obj i

/-- The generating sort is available for evaluation on its least context. -/
theorem retained : Declaration.sort s ∈ (scope (P := P) (.sort s)).declarations :=
  subset_closure _ (Set.mem_singleton _)

variable {i j l : K.Index}
  (hi : Declaration.sort s ∈ (K.piece i).declarations)
  (hj : Declaration.sort s ∈ (K.piece j).declarations)
  (hl : Declaration.sort s ∈ (K.piece l).declarations)

/-- The isomorphism from patch `j` to patch `i` on a shared sort in Definition 10.2. -/
def transition :
    (pieceModel R K D j).carrier s hj ≅ (pieceModel R K D i).carrier s hi :=
  (atSort (R := R) s (retained s)).mapIso (D.iso i j (inside hi) (inside hj))

/-- The transition agrees with evaluation on every common subcontext retaining
the sort. In particular this applies to the whole scope of a primitive. -/
theorem transition_eq {V : DeclarationContext P} (a : V ≤ K.piece i) (b : V ≤ K.piece j)
    (h : Declaration.sort s ∈ V.declarations) :
    transition R K D s (a h) (b h) = (atSort (R := R) s h).mapIso (D.iso i j a b) := by
  have e : 𝟙 _ ≫ (res R (inside h)).map (D.iso i j a b).hom ≫ 𝟙 _ =
      (D.iso i j (inside (a h)) (inside (b h))).hom :=
    D.restrict i j a b (inside h)
  rw [Category.id_comp, Category.comp_id] at e
  apply Iso.ext
  exact congrArg (atSort (R := R) s (retained s)).map e.symm

/-- Diagonal normalization in Definition 10.2 on the original local carrier. -/
theorem transition_self : (transition R K D s hi hi).hom = 𝟙 _ :=
  congrArg (atSort (R := R) s (retained s)).map (D.unit i (inside hi))

/-- The cocycle of Definition 10.2 identifies the two paths used in Theorem 10.3. -/
theorem transition_comp :
    (transition R K D s hj hl).hom ≫ (transition R K D s hi hj).hom =
      (transition R K D s hi hl).hom :=
  congrArg (atSort (R := R) s (retained s)).map
    (D.cocycle i j l (inside hi) (inside hj) (inside hl))

/-- Each descent morphism intertwines the carrier identifications of Theorem 10.3.
The patch maps may be noninvertible. -/
theorem transition_comm {E : Inclusion.Data (presheaf R) K.piece} (f : D ⟶ E) :
    (transition R K D s hi hj).hom ≫ (atSort (R := R) s hi).map (f.app i) =
      (atSort (R := R) s hj).map (f.app j) ≫ (transition R K E s hi hj).hom :=
  congrArg (atSort (R := R) s (retained s)).map (f.comm i j (inside hi) (inside hj))

end SHIGURE.DeclFields
