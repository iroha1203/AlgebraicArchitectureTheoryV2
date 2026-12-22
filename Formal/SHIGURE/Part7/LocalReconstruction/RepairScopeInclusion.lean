import Formal.SHIGURE.Part7.LocalReconstruction.RepairRuleComparison
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Permission inclusions through the reconstruction of Theorem 22.5

## Implementation notes

Neither the action graphs nor the vertex tables depend on the set of
permitted edges. Enlargement weakens precisely the forbidden-edge tests.
Use that same operation in the two original pullbacks, independently of
the chosen chart. This lets us compare entire families of solutions,
including all comparisons with distinct presentation labels.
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

variable {U : Set L.Candidate}

/-- Every primitive test survives permission enlargement. -/
theorem allowed_mono (i : S ⊆ T) {op : ActiveOps R.A} (a : Allowed H L S op) :
    Allowed H L T op :=
  ⟨a.equivariant, a.laws, a.pinned.1, fun e he => a.pinned.2 e (fun h => he (i h))⟩

/-- The inclusion functor on the locally tested graphs. -/
def enlarge (H : Frame K R) (J : I → Type o) (i : S ⊆ T) :
    Table H L S J ⥤ Table H L T J where
  obj A := ⟨A.ops, A.tags, allowed_mono i A.valid⟩
  map f := ⟨f.graph, f.equivariant, f.square, f.pointed⟩
  map_id _ := Hom.ext fun _ _ => rfl
  map_comp _ _ := Hom.ext fun _ _ => rfl

/-- The weakening adds no new maps between two old tables. In particular no stabilizer
can grow on the already admitted objects. -/
def enlargeFullyFaithful (H : Frame K R) (J : I → Type o) (i : S ⊆ T) :
    (enlarge H J i).FullyFaithful where
  preimage f := ⟨f.graph, f.equivariant, f.square, f.pointed⟩
  map_preimage _ := Hom.ext fun _ _ => rfl
  preimage_map _ := Hom.ext fun _ _ => rfl

/-- Identity of permission sets. -/
theorem enlarge_id (H : Frame K R) (J : I → Type o) :
    enlarge H J (Set.Subset.refl S) = 𝟭 _ := rfl

/-- Consecutive permission enlargements retain every primitive graph. -/
theorem enlarge_comp (H : Frame K R) (J : I → Type o) (i : S ⊆ T) (j : T ⊆ U) :
    enlarge H J i ⋙ enlarge H J j = enlarge H J (i.trans j) := rfl

/-- The same permission weakening directly on admissible records. -/
def enlargeRecord (i : S ⊆ T) (A : Adm H L S W) : Adm H L T W :=
  ⟨⟨A.obj.op, A.obj.label⟩, allowed_mono i (accepted A)⟩

/-- All old record comparisons still respect references at every edge that stays forbidden. -/
def enlargeComparison (i : S ⊆ T) {A B : Adm H L S W} (f : A ⟶ B) :
    enlargeRecord i A ⟶ enlargeRecord i B :=
  ObjectProperty.homMk (show Comparison (enlargeRecord i A).obj (enlargeRecord i B).obj from
    ⟨f.hom.raw, f.hom.pointed, fun e he => f.hom.reference e (fun h => he (i h))⟩)

/-- The actual conditional family inclusion uses the old operations, the old labels and
the old comparisons. Both pullback witnesses are recovered uniquely. -/
def enlargeFamily (H : Frame K R) (W : Type d) (i : S ⊆ T) :
    Family H L S W ⥤ Family H L T W where
  obj A := includeRecord H L T W (enlargeRecord i A.fst.fst)
  map f := liftComparison _ _ (enlargeComparison i f.fst.fst)
  map_id _ := comparison_ext fun _ _ => rfl
  map_comp _ _ := comparison_ext fun _ _ => rfl

/-- Endpoint transport leaves the primitive map fixed. -/
theorem family_eqToHom {A B : Family H L S W} (e : A = B) (x : V) (b : R.A x) :
    (eqToHom e).fst.fst.hom.raw.app x b = b := by
  cases e
  rfl

/-- The reflexive enlargement is the actual identity of the two pullbacks. -/
theorem enlargeFamily_id (H : Frame K R) (W : Type d) :
    enlargeFamily H W (Set.Subset.refl S) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => includeRecord_fst_fst A) ?_
  intro A B f
  apply comparison_ext
  intro x b
  change f.fst.fst.hom.raw.app x b =
    (eqToHom (includeRecord_fst_fst B).symm).fst.fst.hom.raw.app x
      (f.fst.fst.hom.raw.app x ((eqToHom (includeRecord_fst_fst A)).fst.fst.hom.raw.app x b))
  rw [family_eqToHom, family_eqToHom]

/-- Consecutive permission enlargements also agree on both pullback witnesses. -/
theorem enlargeFamily_comp (H : Frame K R) (W : Type d) (i : S ⊆ T) (j : T ⊆ U) :
    enlargeFamily H W i ⋙ enlargeFamily H W j = enlargeFamily H W (i.trans j) := rfl

variable (c : W ≃ (∀ i, J i))

/-- Assembly before or after inclusion has identical graphs, labels and comparison maps. -/
theorem enlarge_toFamily (H : Frame K R) (i : S ⊆ T) :
    enlarge H J i ⋙ toFamily c H L T = toFamily c H L S ⋙ enlargeFamily H W i := rfl

/-- Reading the given conditional fiber also commutes strictly with inclusion. -/
theorem enlarge_fromFamily (H : Frame K R) (i : S ⊆ T) :
    enlargeFamily H W i ⋙ fromFamily c H L T = fromFamily c H L S ⋙ enlarge H J i := by
  calc
    _ = (fromFamily c H L S ⋙ toFamily c H L S) ⋙
        enlargeFamily H W i ⋙ fromFamily c H L T := by
      rw [fromFamily_toFamily, Functor.id_comp]
    _ = _ := by
      rw [Functor.assoc, ← Functor.assoc (toFamily c H L S), ← enlarge_toFamily,
        Functor.assoc (enlarge H J i), toFamily_fromFamily, Functor.comp_id]

/-- The edge and vertex coordinates at zero are unchanged, with the inclusions of both
cochain groups of Theorem 11.5. -/
theorem enlarge_toSolution (H : Frame K R) (J : I → Type o) (i : S ⊆ T) :
    enlarge H J i ⋙ toSolution H L T J =
      toSolution H L S J ⋙ solutionInclusion L H i := rfl

/-- The same holds in the original tower on every lift and reidentification. -/
theorem enlarge_toPhysical (H : Frame K R) (J : I → Type o) (i : S ⊆ T) :
    enlarge H J i ⋙ toPhysical H L T J =
      toPhysical H L S J ⋙ repairInclusion L H i := by
  calc
    _ = (enlarge H J i ⋙ toSolution H L T J) ⋙ (solutionEquivalence H L T).inverse :=
      (Functor.assoc (enlarge H J i) (toSolution H L T J)
        (solutionEquivalence H L T).inverse).symm
    _ = toSolution H L S J ⋙ (solutionEquivalence H L S).inverse ⋙ repairInclusion L H i := by
      rw [enlarge_toSolution, Functor.assoc, inverse_natural L H i]
    _ = _ := (Functor.assoc (toSolution H L S J) (solutionEquivalence H L S).inverse
      (repairInclusion L H i)).symm

/-- The entire family-to-repair comparison commutes, independently of the label used to
supply representatives in the inverse direction. -/
theorem enlarge_recovery (H : Frame K R) (w w' : W) (i : S ⊆ T) :
    enlargeFamily H W i ⋙ (ActionRule.toRepairs H L T w').functor =
      (ActionRule.toRepairs H L S w).functor ⋙ repairInclusion L H i := rfl

/-- With the strict fixed identification the bijection on objects itself respects
permission changes. -/
theorem enlarge_strict (i : S ⊆ T) (A : Strict H L S) :
    strictObjects H L T ((enlarge H (fun _ : Unit => Unit) i).obj A) =
      (repairInclusion L H i).obj (strictObjects H L S A) := rfl

end Table

end

end SHIGURE.Reconstruction.RepairRule
