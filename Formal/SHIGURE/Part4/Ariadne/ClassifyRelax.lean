import Formal.SHIGURE.Part4.Ariadne.ClassifyGroups

/-! # Cohomology under permission enlargement in Theorem 11.5

## Implementation notes

In (11.4) the inclusion preserves edge coordinates and acts by the
identity on face cochains. Use `QuotientAddGroup.map` to descend these
maps directly. Choosing representatives for the classes in (11.5)
would require proving independence of those choices separately.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells V}

namespace Layout
variable (L : Layout K) (R : Selection p q X) {S T U : Set L.Candidate}

/-- Restrict the edge inclusion of (11.4) to differences of solutions in (11.5). -/
def incZ1 (i : S ⊆ T) : L.Z1 R S →+ L.Z1 R T :=
  ((L.inc1 R i).comp (L.Z1 R S).subtype).codRestrict (L.Z1 R T) fun z => by
    change L.d1 R T (L.inc1 R i z.val) = 0
    rw [L.d1_inc1 R i]
    exact z.property

/-- The edge cochain underlying `incZ1` is the original correction in the larger scope. -/
theorem incZ1_val (i : S ⊆ T) (z : L.Z1 R S) :
    (L.incZ1 R i z).val = L.inc1 R i z.val := rfl

/-- The identity inclusion fixes each difference of solutions in (11.5). -/
theorem incZ1_refl (z : L.Z1 R S) : L.incZ1 R (Set.Subset.refl S) z = z := rfl

/-- The inclusion `incZ1` preserves the same difference through an intermediate scope. -/
theorem incZ1_trans (i : S ⊆ T) (j : T ⊆ U) (z : L.Z1 R S) :
    L.incZ1 R j (L.incZ1 R i z) = L.incZ1 R (i.trans j) z := rfl

variable {R} (H : Frame K R)

/-- The degree-one map of Theorem 11.5 uses `inc0` to retain the vertex
reidentification relating any two representatives of a class. -/
def incH1 (i : S ⊆ T) : L.H1 S H →+ L.H1 T H :=
  QuotientAddGroup.map
    (Cohomology.intoCycles (L.d0 R S) (L.d1 R S) (L.d1_d0 S H)).range
    (Cohomology.intoCycles (L.d0 R T) (L.d1 R T) (L.d1_d0 T H)).range (L.incZ1 R i) (by
      rintro _ ⟨b, rfl⟩
      exact ⟨L.inc0 R i b, Subtype.ext (L.d0_inc0 R i b)⟩)

/-- The degree-two map of Theorem 11.5 retains the face cocycle and
uses `inc1` to transport any correction realizing its exactness. -/
def incH2 (i : S ⊆ T) : L.H2 S H →+ L.H2 T H :=
  QuotientAddGroup.map
    (Cohomology.intoCycles (L.d1 R S) (L.d2 R) (L.d2_d1 S H)).range
    (Cohomology.intoCycles (L.d1 R T) (L.d2 R) (L.d2_d1 T H)).range (AddMonoidHom.id (L.Z2 R)) (by
      rintro _ ⟨h, rfl⟩
      exact ⟨L.inc1 R i h, Subtype.ext (L.d1_inc1 R i h)⟩)

/-- For the torsor in (11.5), `incH1` takes a difference class to the
class of the same edge correction. -/
theorem incH1_class1 (i : S ⊆ T) (z : L.Z1 R S) :
    L.incH1 H i (L.class1 S H z) = L.class1 T H (L.incZ1 R i z) := rfl

/-- The map `incH2` computes the new class of each unchanged face cocycle. -/
theorem incH2_class2 (i : S ⊆ T) (z : L.Z2 R) :
    L.incH2 H i (L.class2 S H z) = L.class2 T H z := rfl

/-- Under the fixed-part and coherence assumptions of Theorem 11.5,
the specified obstruction is natural for all permission inclusions. -/
theorem incH2_obstruction (i : S ⊆ T) (e : L.P.Fixed H) (a : H.Coherent) :
    L.incH2 H i (L.obstruction S H e a) = L.obstruction T H e a :=
  L.incH2_class2 H i (L.cycle H e a)

/-- The identity inclusion acts trivially on the acting group of (11.5). -/
theorem incH1_refl (c : L.H1 S H) : L.incH1 H (Set.Subset.refl S) c = c :=
  QuotientAddGroup.induction_on c fun _ => rfl

/-- Successive permission inclusions give the direct map on difference classes. -/
theorem incH1_trans (i : S ⊆ T) (j : T ⊆ U) (c : L.H1 S H) :
    L.incH1 H j (L.incH1 H i c) = L.incH1 H (i.trans j) c :=
  QuotientAddGroup.induction_on c fun _ => rfl

/-- The identity inclusion acts trivially on the obstruction group of (11.5). -/
theorem incH2_refl (c : L.H2 S H) : L.incH2 H (Set.Subset.refl S) c = c :=
  QuotientAddGroup.induction_on c fun _ => rfl

/-- Successive permission inclusions give the direct map on all face classes. -/
theorem incH2_trans (i : S ⊆ T) (j : T ⊆ U) (c : L.H2 S H) :
    L.incH2 H j (L.incH2 H i c) = L.incH2 H (i.trans j) c :=
  QuotientAddGroup.induction_on c fun _ => rfl

end Layout
end SHIGURE.Ariadne
