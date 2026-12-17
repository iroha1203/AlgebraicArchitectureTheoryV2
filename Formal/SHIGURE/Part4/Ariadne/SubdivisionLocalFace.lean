import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalEquiv
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeFaces
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordDifferential
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameData

/-! # Local face equations under subdivision in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
open Piece
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (U : Closed K)

/-- The faces of `part e U` are exactly the old retained faces, with
the same signed defects. -/
private theorem cut_faces_equation (H : Frame K R) (c : R.C2 K) :
    (part e U).cut2 F.selection (F.faces K c) = -(part e U).delta (F.frame H) ↔
      U.cut2 R c = -U.delta H := by
  constructor
  · intro hc
    funext f
    have he := congrFun hc ⟨.inl f.val, f.val, f.property, rfl⟩
    change c f.val = -(F.frame H).delta (.inl f.val) at he
    rw [F.delta_eq] at he
    exact he
  · intro hc
    funext b
    rcases b with ⟨_, f, hf, rfl⟩
    change c f = -(F.frame H).delta (.inl f)
    rw [F.delta_eq]
    exact congrFun hc ⟨f, hf⟩

/-- Theorem 11.12. On every closed piece, `foldLocal` preserves
and reflects the face equation defining a local solution. -/
theorem fold_equation (H : Frame K R)
    (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) :
    (part e U).d1 F.selection a.val = -(part e U).delta (F.frame H) ↔
      U.d1 R (F.foldLocal L h U a).val = -U.delta H := by
  let b : F.selection.C1 := extend _ (part e U).edges a.val
  have hb : (part e U).cut1 F.selection b = a.val := cut_extend _ a.val
  have hd := (part e U).d1_cut F.selection b
  rw [hb, F.collapse_d1] at hd
  have hf : U.d1 R (F.foldLocal L h U a).val = U.cut2 R (R.d1 K (F.collapse b)) :=
    U.d1_cut R (F.collapse b)
  rw [hd, hf]
  exact F.cut_faces_equation U H _

/-- Read the same old face in a closed piece. Its fixed test
is unchanged since both face sets use the same inclusion. -/
def localFaces : LocalKernel.C2 (layout e L).P (part e U) F.selection ≃+
    LocalKernel.C2 L.P U R where
  toFun c := ⟨fun f => c.val ⟨.inl f.val, f.val, f.property, rfl⟩, by
    apply (mem_relative (fun f : K.F => R.A (K.tgt f)) L.P.faces _).mpr
    intro f hf
    exact (mem_relative (fun g : (shape e K).F => F.selection.A ((shape e K).tgt g))
      (layout e L).P.faces _).mp c.property ⟨.inl f.val, f.val, f.property, rfl⟩
        ⟨f.val, hf, rfl⟩⟩
  invFun c := LocalKernel.cut2 (layout e L).P (part e U) F.selection
    (F.faceScope L (inflate _ L.P.faces U.faces c))
  left_inv c := by
    apply Subtype.ext
    funext g
    rcases g with ⟨_, f, hf, rfl⟩
    exact extend_mem (fun f : K.F => R.A (K.tgt f))
      (fun a : U.faces => c.val ⟨.inl a.val, a.val, a.property, rfl⟩) hf
  right_inv c := Subtype.ext (cut_extend _ c.val)
  map_add' _ _ := rfl

/-- Theorem 11.12 on each local relative differential. The
supplement contributes zero to every face. -/
theorem fold_d1 (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) :
    F.localFaces L U (LocalKernel.d1 (layout e L).P (part e U) F.selection a) =
      LocalKernel.d1 L.P U R (F.foldLocal L h U a) := by
  apply Subtype.ext
  funext f
  have eq := congrFun (F.collapse_d1 K (extend _ (part e U).edges a.val)) (.inl f.val)
  change F.selection.d1 (shape e K) (extend _ (part e U).edges a.val) (.inl f.val) =
    R.d1 K (extend _ U.edges (F.foldLocal L h U a).val) f.val
  rw [F.extend_fold]
  exact eq

/-- The local equation comparison works with an arbitrary relative
right hand side, whether or not it arises as a signed defect. -/
theorem local_equation (r : LocalKernel.C2 L.P U R)
    (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) :
    LocalKernel.d1 (layout e L).P (part e U) F.selection a = (F.localFaces L U).symm r ↔
      LocalKernel.d1 L.P U R (F.foldLocal L h U a) = r := by
  rw [← (F.localFaces L U).injective.eq_iff, F.fold_d1, AddEquiv.apply_symm_apply]

/-- All fibers of the local linear equation have the same extra
parameter as the signed equation in Theorem 11.12. -/
def localFiber (r : LocalKernel.C2 L.P U R) :
    {a // LocalKernel.d1 (layout e L).P (part e U) F.selection a = (F.localFaces L U).symm r} ≃
      {a // LocalKernel.d1 L.P U R a = r} × F.parameter U where
  toFun a := (⟨F.foldLocal L h U a.val, (F.local_equation L h U r a.val).mp a.property⟩,
    F.firstLocal L U a.val)
  invFun p := ⟨(F.localEdges L h U).symm (p.1.val, p.2), by
    apply (F.local_equation L h U r _).mpr
    change LocalKernel.d1 L.P U R
      (F.localEdges L h U ((F.localEdges L h U).symm (p.1.val, p.2))).1 = r
    rw [AddEquiv.apply_symm_apply]
    exact p.1.property⟩
  left_inv a := Subtype.ext (F.unfold_fold L h U a.val)
  right_inv p := by
    have old := congrArg Prod.fst (F.fold_unfold L h U p.1.val p.2)
    have new := congrArg Prod.snd (F.fold_unfold L h U p.1.val p.2)
    exact Prod.ext (Subtype.ext old) new

end Factor

end SHIGURE.Ariadne.Subdivision
