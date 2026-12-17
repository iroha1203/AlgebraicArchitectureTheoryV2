import Formal.SHIGURE.Part4.Ariadne.ExportedData

/-! # Shared edges and candidate values in the generated comparison of Theorem 11.9

Read any occurrence of an edge in each of the two families. The source
cover recovers the global repair. Projection into a single target chart
already determines the new reading, independently of the other charts.
-/

noncomputable section
namespace SHIGURE.Ariadne.Exported
open Rename Relabel Assembly
open CategoryTheory
universe u v w t i j m n r s u' v' r' s' l o l' o'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {k' : Type o'} [Field k'] [∀ x, Module k' (T.A x)]
  {J : Type l} {J' : Type l'}
  (F : J → Chart k L H)
  (pF : ∀ i j, j ≠ i → (F j).U.edges ⊆ (F i).O)
  (cF : Closed.Covers (fun i => (F i).U))
  (G : J' → Chart k' M H')
  (pG : ∀ i j, j ≠ i → (G j).U.edges ⊆ (G i).O)
  (D : Marking C L M) (S : Set L.Candidate)

/-- Theorem 11.7 applied to the shared entries of Theorem 11.9.
The outside occurrence puts the correction in the public cochain. -/
theorem recover_shared (A : Glue F S) (i : J) (a : Edge V)
    (ha : a ∈ (F i).U.edges) (ho : a ∈ (F i).O) :
    ((Unify.recover F pF cF S).obj A).coord a = (F i).value (A.point i) ⟨a, ha⟩ := by
  have h := Unify.correction (F i) ((Unify.recover F pF cF S).obj A) ⟨a, ha⟩
  rw [Unify.project_recover] at h
  exact h.symm.trans ((F i).get_shared (A.point i) ⟨a, ha⟩ ho).symm

/-- The local projection of `transfer` in Theorem 11.9 uses the
section of the target chart at the chosen index. -/
theorem transfer_point (A : Glue F S) (i' : J') :
    ((transfer F pF cF G pG D S).obj A).point i' =
      (Unify.project (G i') (scope D S)).obj
        (objects D S ((Unify.recover F pF cF S).obj A)) := rfl

/-- Theorem 11.9. The actual operations recovered on the two charts
commute with the primitive isomorphisms, even on private edges. -/
theorem transfer_operation (A : Glue F S) (i : J) (i' : J') (a : Edge V)
    (ha : a ∈ (F i).U.edges) (ha' : C.names.edges a ∈ (G i').U.edges) :
    ((F i).get.obj (A.point i)).op a ≫ (C.j a.2.1).hom =
      (C.j a.1).hom ≫
        ((G i').get.obj (((transfer F pF cF G pG D S).obj A).point i')).op (C.names.edges a) := by
  rw [transfer_point, Unify.operation (G i') _ ⟨C.names.edges a, ha'⟩,
    ← Unify.recover_operation F pF cF A i ⟨a, ha⟩]
  exact Relabel.op D S _ a

/-- Theorem 11.9. On a shared edge of both charts the public values
are conjugate by the isomorphism at the target vertex. -/
theorem transfer_shared (A : Glue F S) (i : J) (i' : J') (a : Edge V)
    (ha : a ∈ (F i).U.edges) (ha' : C.names.edges a ∈ (G i').U.edges)
    (ho : a ∈ (F i).O) (ho' : C.names.edges a ∈ (G i').O) :
    (G i').value (((transfer F pF cF G pG D S).obj A).point i') ⟨C.names.edges a, ha'⟩ =
      Conjugate.kernel R T (C.j a.2.1) ((F i).value (A.point i) ⟨a, ha⟩) := by
  rw [transfer_point, (G i').get_shared _ ⟨C.names.edges a, ha'⟩ ho',
    Unify.correction, Relabel.coordinate,
    ← recover_shared F pF cF S A i a ha ho]
  exact Rename.corrections_apply C _ a

/-- Theorem 11.9. Every candidate is public in any chart containing it,
including forbidden candidates and candidates with no outside occurrence. -/
theorem transfer_candidate (A : Glue F S) (i : J) (i' : J') (d : L.Candidate)
    (hd : d.val ∈ (F i).U.edges) (hd' : (names D d).val ∈ (G i').U.edges) :
    (G i').value (((transfer F pF cF G pG D S).obj A).point i') ⟨(names D d).val, hd'⟩ =
      Conjugate.kernel R T (C.j d.val.2.1) ((F i).value (A.point i) ⟨d.val, hd⟩) := by
  rw [transfer_point, Unify.candidate (G i') _ (names D d) hd',
    ← Unify.recover_candidate F pF cF A i d hd]
  exact Relabel.candidate D S ((Unify.recover F pF cF S).obj A) d

end SHIGURE.Ariadne.Exported
