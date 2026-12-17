import Formal.SHIGURE.Part4.Ariadne.TreeRun

/-! # Refinements before and after assembly in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Tree
open Level Assembly Recode Reassemble CategoryTheory Quiver
universe b l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {J : Type l} {I P Q : Type b}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K) (h : Closed.Covers U) (S : Set L.Candidate) {σ : J → I} {τ : J → P}
open BlockStep

/-- Recovery lemma for Theorem 11.7, step 4. Reading any route to a level is the same as
reading the starting presentation. -/
theorem read_route (t : Forest σ τ) :
    (route k lin L H e fin U h S t).run ⋙ (coding k lin L H e fin U h τ S).get =
      (coding k lin L H e fin U h σ S).get := by
  rw [Path.direct, restore]

variable {M : Type*} (C : M → Chart k L H)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cov : Closed.Covers (fun i => (C i).U))

/-- Theorem 11.7, step 4. Given the inclusion sub of the refinement,
assemble all levels first and then restrict from any containing
parent. The resulting refined component is the direct comparison to
that member of the refined cover. -/
theorem refine_after (t : Forest σ τ) (r : M → P)
    (sub : ∀ a, (C a).U.Sub (nodes k lin L H e fin U τ (r a)).U) (a : M) :
    (route k lin L H e fin U h S t).run ⋙
      (member (nodes k lin L H e fin U τ) S (r a) ⋙
        subchart (nodes k lin L H e fin U τ (r a)) (C a) (sub a) S) =
    changeTo (coding k lin L H e fin U h σ S) (charts C out cov S) ⋙ member C S a := by
  rw [← refinement (nodes k lin L H e fin U τ) (outside U τ) (covers U τ h)
    C out cov r sub S a]
  change ((route k lin L H e fin U h S t).run ⋙
    changeTo (coding k lin L H e fin U h τ S) (charts C out cov S)) ⋙ member C S a = _
  rw [Path.direct, Recode.trans]

/-- Theorem 11.7, step 4. Changing from the cover cov to the initial
presentation (including by a refinement)
before all the assemblies also agrees with a single comparison. -/
theorem change_before (t : Forest σ τ) :
    changeTo (charts C out cov S) (coding k lin L H e fin U h σ S) ⋙
      (route k lin L H e fin U h S t).run =
    changeTo (charts C out cov S) (coding k lin L H e fin U h τ S) := by
  rw [Path.direct, Recode.trans]

end SHIGURE.Ariadne.Tree
