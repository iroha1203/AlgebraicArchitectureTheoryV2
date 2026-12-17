import Formal.SHIGURE.Part4.Ariadne.RenamePath
import Formal.SHIGURE.Part4.Ariadne.ConjugateTransport
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefect

/-! # Comparing transported coordinates at renamed endpoints in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
variable (C : Comparison H H')

/-- Equation (11.1) commutes with the renaming for all paths. -/
theorem rho (a : Quiver.Path x y) (b : R.A x) :
    Conjugate.kernel R T (C.j y) (R.rho a b) =
      T.rho (C.names.graph.mapPath a) (Conjugate.kernel R T (C.j x) b) :=
  Conjugate.transport R T a _ _ _ (base_path C a) b

/-- Equation (11.2) after applying the vertex isomorphisms, with
the target vertex still expressed in terms of the original name. -/
theorem delta_square (f : K.F) :
    T.path (C.names.graph.mapPath (K.left f)) ≫ (C.j (K.tgt f)).inv ≫
      arrow (H.compare f) ≫ (C.j (K.tgt f)).hom =
    T.path (C.names.graph.mapPath (K.right f)) ≫
      T.act (Conjugate.kernel R T (C.j (K.tgt f)) (H.delta f)) := by
  apply (cancel_epi (C.j (K.src f)).hom).mp
  rw [← Category.assoc, ← base_path, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, H.delta_spec, Category.assoc, ← Conjugate.act R T,
    ← Category.assoc, base_path, Category.assoc]

/-- Theorem 11.9. Compare the defect together with its target so
no definitional equality of the two vertex names is needed. -/
theorem delta (f : K.F) :
    (⟨C.names.vertex (K.tgt f), Conjugate.kernel R T (C.j (K.tgt f)) (H.delta f)⟩ :
      Σ y, T.A y) = ⟨K'.tgt (C.face f), H'.delta (C.face f)⟩ := by
  let P := fun a : FaceData Y => ∀ c : T.A a.2.1,
    T.path a.2.2.1 ≫ a.2.2.2.2 = T.path a.2.2.2.1 ≫ T.act c →
    (⟨a.2.1, c⟩ : Σ y, T.A y) = ⟨K'.tgt (C.face f), H'.delta (C.face f)⟩
  have h : P (carry C.names C.j (faceData H f)) := by
    rw [C.valid.compare]
    intro c hc
    exact congrArg (fun d => Sigma.mk (β := T.A) (K'.tgt (C.face f)) d)
      (H'.delta_unique (C.face f) c hc)
  exact h _ (delta_square C f)

end SHIGURE.Ariadne.Rename
