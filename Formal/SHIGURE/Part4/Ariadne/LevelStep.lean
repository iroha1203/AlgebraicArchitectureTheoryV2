import Formal.SHIGURE.Part4.Ariadne.LevelData
import Formal.SHIGURE.Part4.Ariadne.BlockStepComparison

/-! # Each parent on the next level is assembled from its own children -/

noncomputable section
namespace SHIGURE.Ariadne.Level
open Assembly Recode Reassemble CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {J : Type l} {I P : Type*}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K) (h : Closed.Covers U) (σ : J → I)
open BlockStep
variable (r : I → P) (a : P)

/-- Local construction in Theorem 11.7, step 4. The original family U,
leaf assignment σ and parent map r determine the children and their shared
edges. Glue their actual operations and labels before computing (11.9)
at the parent, with its new private coordinates. -/
def assembleAt (S : Set L.Candidate) :
    Glue (nodes k lin L H e fin U σ) S ⥤ (nodes k lin L H e fin U (r ∘ σ) a).Scoped S :=
  BlockStep.select (nodes k lin L H e fin U σ) S (fun i : {i : I // r i = a} => i.val) ⋙
    assemble (fun i : {i : I // r i = a} => nodes k lin L H e fin U σ i.val)
      (siblings k lin L H e fin U σ r a) (nodes k lin L H e fin U (r ∘ σ) a)
      (Level.join U σ r a) S

/-- Theorem 11.7, step 4, one layer of the assembly tree. The closed cover
hypothesis h on the leaves gives coverage at both levels. The fibers of r
provide the child families and their unions, so the comparison computes
each local assembly, including all morphisms. -/
theorem step (S : Set L.Candidate) :
    changeTo (coding k lin L H e fin U h σ S) (coding k lin L H e fin U h (r ∘ σ) S) ⋙
        member (nodes k lin L H e fin U (r ∘ σ)) S a =
      assembleAt k lin L H e fin U σ r a S :=
  change_assemble (nodes k lin L H e fin U σ) (outside U σ) (covers U σ h)
    (nodes k lin L H e fin U (r ∘ σ)) (outside U (r ∘ σ)) (covers U (r ∘ σ) h)
    (fun i : {i : I // r i = a} => i.val) a (siblings k lin L H e fin U σ r a)
    (Level.join U σ r a) S

end SHIGURE.Ariadne.Level
