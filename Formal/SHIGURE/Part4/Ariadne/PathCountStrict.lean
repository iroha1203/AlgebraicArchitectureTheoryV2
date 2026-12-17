import Formal.SHIGURE.Part4.Ariadne.PathCountAction
import Formal.SHIGURE.Part4.Ariadne.PathScopeCover
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationMembers

/-! # Strict reconstruction of all path comparisons in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory Assembly

/-- The fixed subpresentation has no face constraints. -/
theorem fixed_faces :
    ∀ i ∈ design.P.faces, faceDefect (table ∘ ops) cells (fun _ => 0) i = 0 :=
  fun i => i.elim

/-- The two actual generated charts retain the names and shared labels. -/
abbrev charts :=
  atlas ops ops cells (fun _ => 0) aligned design finite_cells fixed_faces part

variable (S : Set design.Candidate)

/-- The strictly matching pairs of objects, with the strict vertex test on arrows. -/
abbrev Joined := Glue charts S

/-- Theorem 11.7 recovers an actual repair from the two pieces. -/
def joinObjects : Joined S ≃ Repairs S :=
  (generatedRows ops ops cells (fun _ => 0) aligned design S finite_cells fixed_faces
    part cover).trans (repairRows ops ops cells (fun _ => 0) aligned design S).symm

/-- Comparisons are recovered bijectively, even at the empty scope. -/
def joinHom (a b : Joined S) :
    (a ⟶ b) ≃ (joinObjects S a ⟶ joinObjects S b) := by
  let r := repairRows ops ops cells (fun _ => 0) aligned design S
  let e := moveEquiv ops ops cells (fun _ => 0) aligned design S (joinObjects S a) (joinObjects S b)
  have h : (joinObjects S a ⟶ joinObjects S b) ≃
      Moves (table ∘ ops) cells design (r (joinObjects S a)).val (r (joinObjects S b)).val := e
  let g := generatedRows ops ops cells (fun _ => 0) aligned design S finite_cells fixed_faces
    part cover
  rw [show r (joinObjects S a) = g a from r.apply_symm_apply _,
      show r (joinObjects S b) = g b from r.apply_symm_apply _] at h
  exact (generatedMoves ops ops cells (fun _ => 0) aligned design S finite_cells fixed_faces
    part cover a b).trans h.symm

/-- Isomorphism classes of the strict assembly. -/
abbrev JoinedClasses := Quotient (isIsomorphicSetoid (Joined S))

/-- Strict assembly also recovers the class column of the table. -/
def joinClasses : JoinedClasses S ≃ Components diagram design S :=
  Quotient.congr (joinObjects S) fun a b =>
    Groupoid.isIsomorphic_iff_nonempty_hom.trans
      ((joinHom S a b).nonempty_congr.trans Groupoid.isIsomorphic_iff_nonempty_hom.symm)

/-- None of the four strict assemblies creates extra automorphisms. -/
def joinAut (a : Joined S) : Unique (Aut a) where
  default := 1
  uniq _ := Aut.ext ((joinHom S a a).injective
    ((hom_unique S (joinObjects S a) (joinObjects S a)).allEq _ _))

end SHIGURE.Ariadne.TwoStep
