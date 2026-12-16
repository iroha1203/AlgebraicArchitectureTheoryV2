import Formal.SHIGURE.Part4.Ariadne.ScopeNative

/-! # Native inclusions of scoped complexes in Theorem 11.5

## Implementation notes

Transport exactly the two subgroup inclusions. The remaining terms
are definitionally the same for all scopes, so the identity works in
every higher degree.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells.{u,v,s,r} V}
variable {R : Selection p q X}

namespace Layout
variable (L : Layout K) {S T U : Set L.Candidate}

/-- The four groups and the trivial tail in the common universe. -/
abbrev terms (R : Selection p q X) (S : Set L.Candidate) :=
  Four.obj (L.C0 R S) (L.C1 R S) (L.C2 R) (L.C3 R)

/-- The three differentials with a zero tail. -/
abbrev maps (R : Selection p q X) (S : Set L.Candidate) :=
  Four.diff (L.d0 R S) (L.d1 R S) (L.d2 R)

/-- The actual inclusions, raised by the same equivalences as the groups. -/
def component (R : Selection p q X) (a : S ⊆ T) :
    ∀ n : ℕ, L.terms R S n ⟶ L.terms R T n
  | 0 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (L.inc0 R a))
  | 1 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (L.inc1 R a))
  | 2 => 𝟙 _
  | 3 => 𝟙 _
  | _ + 4 => 𝟙 _

/-- Naturality of the three differentials and the trivial tail. -/
theorem component_comm (R : Selection p q X) (a : S ⊆ T) (n : ℕ) :
    L.component R a n ≫ L.maps R T n = L.maps R S n ≫ L.component R a (n + 1) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

variable (H : Frame K R)

/-- The native cochain map induced by relaxing permissions. -/
def scopeMap (a : S ⊆ T) : L.scopedComplex H S ⟶ L.scopedComplex H T :=
  CochainComplex.ofHom _ _ (Four.sq _ _ _ (L.d1_d0 S H) (L.d2_d1 S H))
    _ _ (Four.sq _ _ _ (L.d1_d0 T H) (L.d2_d1 T H))
    (L.component R a) (L.component_comm R a)

/-- The components are the original inclusions in degrees zero and one
and identities in all other degrees. -/
theorem scopeMap_f (a : S ⊆ T) (n : ℕ) : (L.scopeMap H a).f n = L.component R a n := rfl

/-- In degree zero the component is the inclusion of vertex cochains. -/
theorem scopeMap_zero (a : S ⊆ T) :
    (L.scopeMap H a).f 0 = AddCommGrpCat.ofHom
      (Four.raised.{max u v s r t} (L.inc0 R a)) := rfl

/-- In degree one the component is the inclusion of edge cochains. -/
theorem scopeMap_one (a : S ⊆ T) :
    (L.scopeMap H a).f 1 = AddCommGrpCat.ofHom
      (Four.raised.{max u v s r t} (L.inc1 R a)) := rfl

/-- Face cochains are unchanged. -/
theorem scopeMap_two (a : S ⊆ T) : (L.scopeMap H a).f 2 = 𝟙 _ := rfl

/-- Three-cell cochains are unchanged. -/
theorem scopeMap_three (a : S ⊆ T) : (L.scopeMap H a).f 3 = 𝟙 _ := rfl

/-- The zero tail carries the identity. -/
theorem scopeMap_tail (a : S ⊆ T) (n : ℕ) : (L.scopeMap H a).f (n + 4) = 𝟙 _ := rfl

/-- The identity inclusion is the identity of complexes. -/
theorem scopeMap_id : L.scopeMap H (Set.Subset.refl S) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

/-- Composition agrees with successive relaxation in every degree. -/
theorem scopeMap_comp (a : S ⊆ T) (b : T ⊆ U) :
    L.scopeMap H a ≫ L.scopeMap H b = L.scopeMap H (a.trans b) := by
  apply HomologicalComplex.Hom.ext
  funext n
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

end Layout
end SHIGURE.Ariadne
