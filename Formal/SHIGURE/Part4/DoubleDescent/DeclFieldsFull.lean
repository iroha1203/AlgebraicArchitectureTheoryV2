import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsRestriction

/-!
# Recovery of all primitive structure maps on declaration covers (Theorem 10.3)

## Implementation notes

For two global models, successive restrictions keep exactly the same carriers.
Their canonical overlap maps are identities. The square of Definition 10.2 on
the scope of one sort therefore identifies the two local components directly.
Choose a piece per sort to construct the arrow, then a piece per declaration
to check preservation on all its arguments at once.
-/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U : DeclarationContext P} (K : DeclarationCover U)
  {A B : Model R U} (f : (comparison R K).obj A ⟶ (comparison R K).obj B)

/-- View a component of the descent morphism as a map of the actual reducts. -/
private abbrev pieceMap (i : K.Index) :
    Hom ((res R (K.subset i)).obj A) ((res R (K.subset i)).obj B) :=
  f.app i

/-- The carrier maps of Theorem 10.3, using the piece chosen for each sort. -/
private def assembleMaps : Maps A.carrier B.carrier :=
  fun s h => (pieceMap R K f (K.index h)).app s (K.mem_index h)

/-- The overlap square on the least context of a sort makes the choice
in `assembleMaps` independent of the piece. -/
private theorem assembleMaps_app (s : P.signature.SortType) (i : K.Index)
    (hi : Declaration.sort s ∈ (K.piece i).declarations) :
    assembleMaps R K f s (K.subset i hi) = (pieceMap R K f i).app s hi := by
  let j := K.index (K.subset i hi)
  have hj : Declaration.sort s ∈ (K.piece j).declarations := K.mem_index (K.subset i hi)
  have sq : 𝟙 _ ≫ (res R (inside hj)).map (pieceMap R K f j) =
      (res R (inside hi)).map (pieceMap R K f i) ≫ 𝟙 _ :=
    f.comm j i (inside hj) (inside hi)
  rw [Category.id_comp, Category.comp_id] at sq
  have hs : Declaration.sort s ∈ (scope (P := P) (.sort s)).declarations :=
    subset_closure _ (Set.mem_singleton _)
  exact congrArg (atSort (R := R) s hs).map sq

/-- Assemble a structure map in Theorem 10.3. Each primitive preservation
condition holds in a piece containing the declaration and its entire scope. -/
def assemble : A ⟶ B where
  app := assembleMaps R K f
  pres d h := by
    obtain ⟨i, hi⟩ := K.covers h
    have e : (fun s (k : Declaration.sort s ∈ (scope d).declarations) =>
        assembleMaps R K f s (inside h k)) =
        (fun s k => (pieceMap R K f i).app s (inside hi k)) := by
      funext s k
      exact assembleMaps_app R K f s i (inside hi k)
    rw [e]
    exact (pieceMap R K f i).pres d hi

/-- Restriction recovers the prescribed structure map on every piece. -/
theorem assemble_piece (i : K.Index) :
    (res R (K.subset i)).map (assemble R K f) = f.app i :=
  hom_ext fun s h => assembleMaps_app R K f s i h

/-- Theorem 10.3 for arbitrary arrows between the images of global models. -/
theorem existsUnique_preimage : ∃! m : A ⟶ B, (comparison R K).map m = f := by
  refine ⟨assemble R K f, Inclusion.Data.ext (assemble_piece R K f), ?_⟩
  intro m hm
  apply hom_ext
  intro s h
  obtain ⟨i, hi⟩ := K.covers h
  exact (congrArg (fun g => (pieceMap R K g i).app s hi) hm).trans
    (assembleMaps_app R K f s i hi).symm

/-- Existence in Theorem 10.3 gives fullness for all primitive structure maps. -/
instance comparisonFull : (comparison R K).Full where
  map_surjective f := (existsUnique_preimage R K f).exists

/-- Uniqueness in Theorem 10.3 detects equality on the declaration cover. -/
instance comparisonFaithful : (comparison R K).Faithful where
  map_injective := by
    intro A B m n h
    exact (existsUnique_preimage R K ((comparison R K).map n)).unique h rfl

end SHIGURE.DeclFields
