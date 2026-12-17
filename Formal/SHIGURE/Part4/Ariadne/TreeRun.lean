import Formal.SHIGURE.Part4.Ariadne.TreeData
import Formal.SHIGURE.Part4.Ariadne.TreePath
import Formal.SHIGURE.Part4.Ariadne.LevelUnique

/-! # Evaluation of arbitrary assembly orders through the actual intermediate charts -/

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

/-- Theorem 11.7, step 4. The original closed cover and finite cell data
generate each layer independently of S. Evaluate the layers using their
presentations. The comparison at each node is computed below. -/
def route (t : Forest σ τ) :
    Path (coding k lin L H e fin U h σ S) (coding k lin L H e fin U h τ S) := by
  induction t with
  | start => exact .stay _
  | parent _ _ ih => exact .chain ih (.move _ _)

/-- Local computation lemma for Theorem 11.7, step 4. The parent map r
selects the children. The computed value at each parent is obtained by
actually assembling its children after all the preceding layers. -/
theorem run_parent (t : Forest σ τ) (r : P → Q) (a : Q) :
    (route k lin L H e fin U h S (t.parent r)).run ⋙
      BlockStep.member (nodes k lin L H e fin U (r ∘ τ)) S a =
    (route k lin L H e fin U h S t).run ⋙ assembleAt k lin L H e fin U τ r a S := by
  change (route k lin L H e fin U h S t).run ⋙
    (changeTo (coding k lin L H e fin U h τ S) (coding k lin L H e fin U h (r ∘ τ) S) ⋙
      BlockStep.member (nodes k lin L H e fin U (r ∘ τ)) S a) = _
  rw [Level.step]

/-- Order independence in Theorem 11.7, step 4. Two assembly trees
from the same cover with equal final partitions agree on both
objects and morphisms. -/
theorem order (t t' : Forest σ τ) :
    (route k lin L H e fin U h S t).run = (route k lin L H e fin U h S t').run :=
  Path.commutes _ _

end SHIGURE.Ariadne.Tree
