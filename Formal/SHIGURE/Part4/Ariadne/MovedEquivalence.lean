import Formal.SHIGURE.Part4.Ariadne.MovedRecovery

/-! # Returning from general identifications to repairs in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate)

/-- Equip each repair with the identity change of diagram. -/
def recordFunctor : Repair H L S ⥤ Moved H L S where
  obj := Repair.record
  map := Reident.record
  map_id _ := MovedHom.ext rfl
  map_comp _ _ := MovedHom.ext rfl

/-- Recover the recorded physical repair and its reidentifications. -/
def originalFunctor : Moved H L S ⥤ Repair H L S where
  obj := Moved.original
  map f := f.beta
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original repair is recovered strictly. -/
theorem record_original_id : recordFunctor H L S ⋙ originalFunctor H L S = 𝟭 _ := rfl

/-- The comparison from the strict record uses the recorded change itself. -/
def Moved.restore (A : Moved H L S) : A.original.record ⟶ A where
  beta := 𝟙 _
  gamma := A.changeIso
  square := by
    rw [Reident.rigid_id_iso, Iso.refl_trans]
    exact Iso.refl_trans _

/-- On the side of general identifications the return is a natural isomorphism. -/
def originalRecordIso :
    originalFunctor H L S ⋙ recordFunctor H L S ≅ 𝟭 (Moved H L S) :=
  NatIso.ofComponents (fun A => asIso (A.restore H L S)) fun {A B} f => by
    apply MovedHom.ext
    exact (Category.comp_id f.beta).trans (Category.id_comp f.beta).symm

/-- The equivalence of Proposition 11.5a with recorded general identifications. -/
def recordEquivalence : Repair H L S ≌ Moved H L S :=
  CategoryTheory.Equivalence.mk (recordFunctor H L S) (originalFunctor H L S)
    (eqToIso (record_original_id H L S).symm) (originalRecordIso H L S)

/-- The displayed half of the counit is exactly the chosen change of presentation. -/
theorem record_counit_gamma (A : Moved H L S) :
    ((recordEquivalence H L S).counitIso.hom.app A).gamma = A.changeIso := rfl

/-- The physical half of the same comparison is the identity. -/
theorem record_counit_beta (A : Moved H L S) :
    ((recordEquivalence H L S).counitIso.hom.app A).beta = 𝟙 A.original := rfl

/-- The functor takes a reidentification to the same actual vertex components. -/
theorem record_app {A B : Repair H L S} (f : A ⟶ B) (x : V) :
    ((recordEquivalence H L S).functor.map f).gamma.hom.app (Shape.vertex K x) =
      arrow (f.app x) := rfl

end SHIGURE.Ariadne
