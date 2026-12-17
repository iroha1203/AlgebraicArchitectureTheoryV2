import Formal.SHIGURE.Part4.Ariadne.RepresentData
import Formal.SHIGURE.Part4.Ariadne.RecodeGlobalBasis
import Formal.SHIGURE.Part4.Ariadne.RecodeInputLabels

/-! # Computing changes of internal kernel bases in Theorem 11.7, step 5

The finite sum uses the old basis of each kernel in (11.9). Each new
coordinate is read by its linear form. The labels of (11.10) already
lie in the vertex space, independently of both kernel bases.
-/

namespace SHIGURE.Ariadne.Represent
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
open Module Visible Recode
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}

section Local
variable (C : Chart k L H) {I I' : Type*} (b : Basis I k (Hidden C)) (c : Basis I' k (Hidden C))

/-- Theorem 11.7, step 5. Local correctness of `transform` for (11.9).
The finite source basis is supplied by the effective kernel presentation. -/
theorem hidden_coefficients [Fintype I] (z : Values C) (x : I →₀ k) :
    let y : Values C × (I' →₀ k) := (changeTo (inBasis C b) (inBasis C c)).obj (z, x)
    y.1 = z ∧ ∀ j, y.2 j = transform b c.coord x j := by
  rw [Recode.coefficients C b c z x]
  exact ⟨rfl, fun j => (transform_apply b c x j).symm⟩

/-- Theorem 11.7, step 5. Local arrow computation for `inBasis`.
With the vertex space of (11.10) fixed, copying the label works for arbitrary bases. -/
theorem hidden_label {a a' : InducedCategory C.Obj (expand C b)} (f : a ⟶ a') :
    label ((changeTo (inBasis C b) (inBasis C c)).map f).hom = label f.hom :=
  congrArg (fun F : InducedCategory C.Obj (expand C b) ⥤ C.Obj => label (F.map f))
    (expand_change C b c)

end Local

variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U)) (S : Set L.Candidate)
  {I I' : J → Type*} (b : ∀ i, Basis (I i) k (Hidden (C i)))
  (c : ∀ i, Basis (I' i) k (Hidden (C i)))

/-- Theorem 11.7, step 5. Correctness of `transform` for the whole strict family.
The closed cover keeps shared edges public as in step 1. Each effective kernel
presentation supplies a finite source basis, independently for each member. -/
theorem all_hidden_coefficients [∀ i, Fintype (I i)] (d : Data C S) (x : ∀ i, I i →₀ k) :
    let y : Data C S × (∀ i, I' i →₀ k) :=
      (changeTo (inBases C outside cover S b) (inBases C outside cover S c)).obj (d, x)
    y.1 = d ∧ ∀ i j, y.2 i j = transform (b i) (c i).coord (x i) j := by
  rw [Recode.all_coefficients C outside cover S b c d x]
  exact ⟨rfl, fun i j => (transform_apply (b i) (c i) (x i) j).symm⟩

/-- Theorem 11.7, step 5. Arrow computation for `inBases` on the closed
cover with shared edges public. The vertex spaces of (11.10) stay fixed,
so copying every label also handles all automorphisms. -/
theorem all_hidden_labels {a a' : InducedCategory (Glue C S) (expandAll C S b)}
    (f : a ⟶ a') (i : J) :
    label (((changeTo (inBases C outside cover S b)
      (inBases C outside cover S c)).map f).hom.part i) = label (f.hom.part i) :=
  Recode.same_label C S (expand_all_change C outside cover S b c) f i

end SHIGURE.Ariadne.Represent
