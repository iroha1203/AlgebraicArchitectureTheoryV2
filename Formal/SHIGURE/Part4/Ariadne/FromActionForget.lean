import Formal.SHIGURE.Part4.Ariadne.FromActionData

/-! # Removing the unique source and evaluation witnesses in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}
open CategoryTheory.Limits SemanticChanges ConstrainedChanges
attribute [local instance] output

/-- The source identification has the unique possible underlying automorphism. -/
theorem fixed_source (A : Family H L S W) :
    A.fst.iso.hom.iso = Iso.refl (Active.initialModel H) :=
  Active.initialModel_iso_eq_refl _

/-- The unique evaluation witness lies in the entire singleton. -/
theorem value (A : Family H L S W) : A.snd.as.val = () := Subsingleton.elim _ _

/-- A comparison in the conditional fiber is determined by the comparison of records. -/
theorem family_ext {A B : Family H L S W} {f g : A ⟶ B} (h : f.fst.fst = g.fst.fst) :
    f = g :=
  CategoricalPullback.hom_ext
    (CategoricalPullback.hom_ext h (Subsingleton.elim _ _)) (Subsingleton.elim _ _)

/-- Any comparison of admissible records preserves both of the actual witnesses. -/
def liftComparison (A B : Family H L S W) (f : A.fst.fst ⟶ B.fst.fst) : A ⟶ B where
  fst := endpointFiberHom _ _ f (by
    apply Core.hom_ext
    exact (Active.initialModelIsInitial H).hom_ext _ _)
  snd := eqToHom (congrArg Discrete.mk (Subsingleton.elim A.snd.as B.snd.as))
  w := Subsingleton.elim _ _

/-- All comparisons are recovered, independently of the chosen labels. -/
def familyHomEquiv (A B : Family H L S W) : (A ⟶ B) ≃ (A.fst.fst ⟶ B.fst.fst) where
  toFun f := f.fst.fst
  invFun := liftComparison A B
  left_inv _ := family_ext rfl
  right_inv _ := rfl

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (W : Type s)

/-- The record projection from the two actual categorical pullbacks. -/
def forgetWitnesses : Family H L S W ⥤ Adm H L S W where
  obj A := A.fst.fst
  map f := f.fst.fst
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The source and evaluation constraints introduce no new objects up to isomorphism
and no additional freedom on comparisons. -/
theorem forgetWitnesses_isEquivalence : (forgetWitnesses H L S W).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ e => family_ext e⟩
  full := ⟨fun {A B} f => ⟨liftComparison A B f, rfl⟩⟩
  essSurj := ⟨fun A => ⟨includeRecord H L S W A, ⟨Iso.refl _⟩⟩⟩

end ActionRule
end SHIGURE.Ariadne
