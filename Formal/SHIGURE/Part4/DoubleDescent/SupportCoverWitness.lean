import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverReferences
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectMatching

/-! # Designated witnesses on a single patch (Setting 10.1 and Theorem 10.3) -/

namespace SHIGURE.SupportCover
open DeclarationContext Inclusion Inclusion.Native
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  {Γ : List P.signature.SortType} {s : P.signature.SortType}
  (p : Formula P.signature (s :: Γ)) (extra : Set (Declaration P))

/-- Restrict a specified value and its inputs together, preserving and
reflecting the formula at precisely this assignment. -/
theorem local_witness (h : Together cover (fun _ : Unit => witness p extra)) (M : Models U)
    (y : M.obj.carrier s) (v : Assignment M.obj.carrier Γ) :
    ∃ i, extra ⊆ (cover.piece i).declarations ∧
      ∃ (hp : Declaration.formulaSupport p ⊆ (cover.piece i).declarations)
        (t : Assignment (M.obj.restrict (cover.subset i)).carrier (s :: Γ)),
        mapAssignment (selectedMap (cover.piece i) M.obj.carrier)
          ((Declaration.sorts_subset_formulaSupport p).trans hp) t = Assignment.cons y v ∧
        ((M.obj.restrict (cover.subset i)).evaluation.holds p hp t ↔
          M.obj.evaluation.holds p (fun _ r => cover.subset i (hp r)) (Assignment.cons y v)) := by
  obtain ⟨i, keep, aux⟩ := (witness_iff cover p extra).mp h
  have hp := (Declaration.formulaContext_le_iff p).mp keep
  obtain ⟨t, ht⟩ := mapAssignment_surjective (selectedMap (cover.piece i) M.obj.carrier)
    (fun r hr => (selectedMap_bijective M.obj.carrier r hr).2)
    ((Declaration.sorts_subset_formulaSupport p).trans hp) (Assignment.cons y v)
  refine ⟨i, aux, hp, t, ht, ?_⟩
  rw [M.obj.restrict_holds_iff, ht]

/-- Reading the selected values in the original coordinates of a
descent datum carries the same witness and the same free inputs. -/
theorem aligned_holds (A : Data (modelPresheaf P) cover.piece) (i : cover.Index)
    (hp : Declaration.formulaSupport p ⊆ (cover.piece i).declarations)
    (t : Assignment (aligned cover A i).obj.carrier (s :: Γ)) :
    (aligned cover A i).obj.evaluation.holds p hp t ↔
      (pieceModel cover A i).obj.evaluation.holds p hp
        (mapAssignment (readCarrier (pieceModel cover A i) (carrier cover A)
          (fun r hr => (identify cover A r hr).symm))
          ((Declaration.sorts_subset_formulaSupport p).trans hp) t) :=
  (pieceModel cover A i).obj.evaluation.holds_pullback_iff le_rfl _
    (readCarrier_bijective _ _ _) p hp t

/-- An assignment evaluated after rewriting the ambient model along
an equality retains exactly its truth value. -/
theorem holds_cast {V : DeclarationContext P} {B C : Models V} (eq : B = C)
    (hp : Declaration.formulaSupport p ⊆ V.declarations)
    (t : Assignment B.obj.carrier (s :: Γ)) :
    B.obj.evaluation.holds p hp t ↔
      C.obj.evaluation.holds p hp (eq ▸ t) := by
  subst C
  exact Iff.rfl

/-- A specified global witness is read in the original patch, not just
the transported patch. The displayed equation fixes all of its coordinates. -/
theorem global_witness (h : Together cover (fun _ : Unit => witness p extra))
    (A : Data (modelPresheaf P) cover.piece)
    (y : (global cover A).obj.carrier s) (v : Assignment (global cover A).obj.carrier Γ) :
    ∃ i, extra ⊆ (cover.piece i).declarations ∧
      ∃ (hp : Declaration.formulaSupport p ⊆ (cover.piece i).declarations)
        (t : Assignment ((global cover A).restrict (cover.subset i)).obj.carrier (s :: Γ)),
        mapAssignment (selectedMap (cover.piece i) (global cover A).obj.carrier)
          ((Declaration.sorts_subset_formulaSupport p).trans hp) t = Assignment.cons y v ∧
        ((global cover A).obj.evaluation.holds p (fun _ r => cover.subset i (hp r))
          (Assignment.cons y v) ↔
        (pieceModel cover A i).obj.evaluation.holds p hp
          (mapAssignment (readCarrier (pieceModel cover A i) (carrier cover A)
            (fun r hr => (identify cover A r hr).symm))
            ((Declaration.sorts_subset_formulaSupport p).trans hp)
            (show Assignment (aligned cover A i).obj.carrier (s :: Γ) from
              global_piece cover A i ▸ t))) := by
  obtain ⟨i, hi, hp, t, ht, he⟩ := local_witness cover p extra h (global cover A) y v
  exact ⟨i, hi, hp, t, ht, he.symm.trans ((holds_cast p (global_piece cover A i) hp t).trans
    (aligned_holds cover p A i hp _))⟩

end SHIGURE.SupportCover
