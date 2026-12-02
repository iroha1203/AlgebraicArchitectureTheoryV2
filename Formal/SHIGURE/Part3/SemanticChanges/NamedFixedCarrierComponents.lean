import Formal.SHIGURE.Part3.SemanticChanges.NamedFixedRealizationFamily

/-! # Recovery of fixed carrier components

The two identifications with the common reference force the carrier maps
on the image of the fixed names. Only the complementary sorts have an
independent comparison symbol. -/

open CategoryTheory
universe b bh j jh i ih ch c s v w
noncomputable section
namespace SHIGURE.SemanticChanges.NamedFixed

variable {B : Type b} [Category.{bh} B] {J : Type j} [Category.{jh} J]
variable (P : CoefficientTheoryFamily.{b,j,bh,jh,ch,c} B J) (b : B)

/-- Setting 7.1's underlying carrier functors and the action of the
actual theory pullback on their objects and maps. -/
structure CarrierReading where
  SortName : J → Type s
  category : Cat.{v,w}
  carrier (x : J) : P.fiber b x ⥤ (SortName x → category)
  faithful (x : J) : (carrier x).Faithful
  onSort {x y : J} (f : x ⟶ y) : SortName x → SortName y
  pullObj {x y : J} (f : x ⟶ y) (A : P.fiber b y) (s : SortName x) :
    (carrier x).obj ((P.theoryPullback b f).obj A) s = (carrier y).obj A (onSort f s)
  pullMap {x y : J} (f : x ⟶ y) {A C : P.fiber b y} (h : A ⟶ C) (s : SortName x) :
    (carrier x).map ((P.theoryPullback b f).map h) s ≫ eqToHom (pullObj f C s) =
      eqToHom (pullObj f A s) ≫ (carrier y).map h (onSort f s)

namespace CarrierReading
variable {P b} (E : CarrierReading.{b,bh,j,jh,ch,c,s,v,w} P b)
variable {I : Type i} [Category.{ih} I] {K : J} (T : I ⥤ Under K) (V : Reference P K)

/-- The value of a fixed component is forced by *both* independent
reference identifications. This calculation is valid before imposing any
primitive preservation equation on the variable maps. -/
def fixedComponent {x : I} (A C : Model P T V b x) (r : E.SortName K) :
    (E.carrier (label T x)).obj A.model (E.onSort (inclusion T x) r) ⟶
    (E.carrier (label T x)).obj C.model (E.onSort (inclusion T x) r) :=
  eqToHom (E.pullObj (inclusion T x) A.model r).symm ≫
    (E.carrier K).map (A.fixed.hom ≫ C.fixed.inv) r ≫ eqToHom (E.pullObj (inclusion T x) C.model r)

/-- Fixing the reference arrow is equivalent to the elementary component
equations because the actual reference carrier functor is faithful. -/
theorem fixes_iff {x : I} (A C : Model P T V b x) (h : A.model ⟶ C.model) :
    Fixes P T V A C h ↔ ∀ r, (E.carrier (label T x)).map h (E.onSort (inclusion T x) r) =
      E.fixedComponent T V A C r := by
  let u : K ⟶ label T x := inclusion T x
  have component (r : E.SortName K) :
      (E.carrier (label T x)).map h (E.onSort u r) =
        eqToHom (E.pullObj u A.model r).symm ≫
          (E.carrier K).map ((P.theoryPullback b u).map h) r ≫
          eqToHom (E.pullObj u C.model r) := by
    simpa [Category.assoc] using congrArg
      (fun k => eqToHom (E.pullObj u A.model r).symm ≫ k) (E.pullMap u h r).symm
  constructor
  · intro fixed r
    have k : (P.theoryPullback b u).map h = A.fixed.hom ≫ C.fixed.inv := by
      apply (cancel_mono C.fixed.hom).mp
      simpa [Category.assoc] using fixed
    rw [component r, k]
    rfl
  · intro fixed
    letI := E.faithful K
    have k : (P.theoryPullback b u).map h = A.fixed.hom ≫ C.fixed.inv := by
      apply (E.carrier K).map_injective
      funext r
      have hr := fixed r
      rw [component r] at hr
      change eqToHom _ ≫ _ ≫ eqToHom _ = eqToHom _ ≫ _ ≫ eqToHom _ at hr
      exact (cancel_mono (eqToHom (E.pullObj u C.model r))).mp
        ((cancel_epi (eqToHom (E.pullObj u A.model r).symm)).mp hr)
    change (P.theoryPullback b u).map h ≫ C.fixed.hom = _
    rw [k, Category.assoc, C.fixed.inv_hom_id, Category.comp_id]

/-- The sorts outside the image of the shared names carry independent comparison symbols. -/
abbrev VariableSort (x : I) := {s : E.SortName (label T x) // s ∉ Set.range (E.onSort (inclusion T x))}

/-- These are the independent symbol assignments on the original target
carrier, not a map into an already fixed semantic Hom type. -/
abbrev Values {x y : I} (q : x ⟶ y) (A : Model P T V b x) (C : Model P T V b y) :=
  ∀ s : E.VariableSort T x, (E.carrier (label T x)).obj A.model s.val ⟶
    (E.carrier (label T y)).obj C.model (E.onSort (translation T q) s.val)

/-- Restore the fixed components, including the effect of κ on the middle
reduct. Target reindexing is the evaluation of the actual interpretation. -/
def restore {x y : I} (q : x ⟶ y) (A : Model P T V b x) (C : Model P T V b y)
    (H : E.Values T V q A C) (s : E.SortName (label T x)) :
    (E.carrier (label T x)).obj A.model s ⟶
      (E.carrier (label T y)).obj C.model (E.onSort (translation T q) s) := by
  classical
  by_cases fixed : s ∈ Set.range (E.onSort (inclusion T x))
  · let r := fixed.choose
    have e : E.onSort (inclusion T x) r = s := fixed.choose_spec
    exact eqToHom (congrArg ((E.carrier (label T x)).obj A.model) e.symm) ≫
      E.fixedComponent T V A ((pullback P T V b q).obj C) r ≫
      eqToHom (congrArg ((E.carrier (label T x)).obj ((P.theoryPullback b (translation T q)).obj C.model)) e) ≫
      eqToHom (E.pullObj (translation T q) C.model s)
  · exact H ⟨s,fixed⟩

/-- Restoring the full comparison leaves every independently assigned symbol at its given value. -/
theorem restore_variable {x y : I} (q : x ⟶ y) (A : Model P T V b x) (C : Model P T V b y)
    (H : E.Values T V q A C) (s : E.VariableSort T x) :
    E.restore T V q A C H s.val = H s := by
  simp [restore, s.property]

/-- Injectivity here comes from the closed named subsignature in each
concrete constructor. The expression exhibits the fixed identity under
the actual identifications, regardless of the witness used by restoration. -/
theorem restore_fixed {x y : I} (q : x ⟶ y) (A : Model P T V b x) (C : Model P T V b y)
    (H : E.Values T V q A C) (inj : Function.Injective (E.onSort (inclusion T x))) (r : E.SortName K) :
    E.restore T V q A C H (E.onSort (inclusion T x) r) =
      E.fixedComponent T V A ((pullback P T V b q).obj C) r ≫
        eqToHom (E.pullObj (translation T q) C.model (E.onSort (inclusion T x) r)) := by
  classical
  let u : E.SortName K → E.SortName (label T x) := E.onSort (inclusion T x)
  have recover (r' : E.SortName K) (e : u r' = u r) :
      eqToHom (congrArg ((E.carrier (label T x)).obj A.model) e.symm) ≫
        E.fixedComponent T V A ((pullback P T V b q).obj C) r' ≫
        eqToHom (congrArg ((E.carrier (label T x)).obj
          ((P.theoryPullback b (translation T q)).obj C.model)) e) ≫
        eqToHom (E.pullObj (translation T q) C.model (u r)) =
      E.fixedComponent T V A ((pullback P T V b q).obj C) r ≫
        eqToHom (E.pullObj (translation T q) C.model (u r)) := by
    obtain rfl := inj e
    simp
  unfold restore
  split
  · rename_i h
    exact recover h.choose h.choose_spec
  · rename_i h
    exact False.elim (h ⟨r, rfl⟩)

end CarrierReading
end SHIGURE.SemanticChanges.NamedFixed
end
