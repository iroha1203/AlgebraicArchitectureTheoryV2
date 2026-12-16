import Formal.SHIGURE.Part4.Ariadne.RecodeInput

/-! # Reading the comparison in the original edge and vertex kernels -/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Module
variable {I I' I'' : V → Type*}
  (b : ∀ x, Basis (I x) k (R.A x)) (b' : ∀ x, Basis (I' x) k (R.A x))
  (b'' : ∀ x, Basis (I'' x) k (R.A x))
variable (C : J → Chart k L H) (S : Set L.Candidate)
variable (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
open Unify

/-- The candidate array is expressed at the same edge name as the
correction of the recovered global repair. -/
theorem input_candidate (a : Display b C S) (i : J) (d : L.Candidate)
    (hd : d.val ∈ (C i).U.edges) :
    (pairAt b C S a i ⟨d.val, hd⟩).1 =
      (b d.val.2.1).repr (((input b C S outside cover).get.obj a).coord d.val) := by
  unfold pairAt
  rw [← decoded b C S]
  exact congrArg (b d.val.2.1).repr (recover_candidate C outside cover (decode b C S a) i d hd).symm

variable {a a' : Display b C S}

/-- The whole comparison label is recorded in the chosen vertex basis. -/
def labelAt (f : a ⟶ a') (i : J) (x : (C i).U.vertices) : I x.val →₀ k :=
  (b x.val).repr ((label (f.hom.part i)).val x)

/-- The coefficient vector is that of the actual recovered reidentification. -/
theorem input_label (f : a ⟶ a') (i : J) (x : (C i).U.vertices) :
    labelAt b C S f i x =
      (b x.val).repr (((input b C S outside cover).get.map f).vertex x.val) :=
  congrArg (b x.val).repr (recover_label C outside cover f.hom i x).symm

/-- A functor equality on strict families identifies whole labels:
the two equality transports contribute zero. -/
theorem same_label {M : Type*} [Category M] {F G : M ⥤ Glue C S}
    (h : F = G) {p q : M} (f : p ⟶ q) (i : J) :
    label ((F.map f).part i) = label ((G.map f).part i) := by
  cases h
  rfl

/-- Every component of a comparison, including an automorphism, changes
coordinates by the full vertex basis transformation. -/
theorem convert_label (f : a ⟶ a') (i : J) (x : (C i).U.vertices) :
    labelAt b' C S ((convert b b' C S outside cover).map f) i x =
      convertAt b b' x.val (labelAt b C S f i x) := by
  have he := same_label C S (convert_decoded b b' C S outside cover) f i
  unfold labelAt
  rw [convert_repr]
  exact congrArg (b' x.val).repr (congrFun (congrArg Subtype.val he) x)

end SHIGURE.Ariadne.Recode
