import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedTransport

/-! # Equality-induced shared carrier maps on native copying models -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CopyingTheory

open AlgebraicGeometry CategoryTheory SHIGURE.Copying

variable {S T : Theory.{u}} {K : Signature.{u}} {X Y : Scheme.{u}}

/-- An original carrier arrow is the equality-induced identity on the named
shared sorts. The endpoints need not yet be packaged as fixed models. -/
def HasSharedIdentity (names : Subsignature K S.signature)
    {A B : Models S X} (f : A ⟶ B) : Prop :=
  ∀ s : K.SortType, ∃ e : A.obj.carrier (names.val.onSort s) = B.obj.carrier (names.val.onSort s),
    f.hom.onSort (names.val.onSort s) = eqToHom e

namespace HasSharedIdentity

variable {names : Subsignature K S.signature} {A B C : Models S X}

/-- With a specified common reduct, this property is the original fixed-Hom condition. -/
theorem iff_fixes {data : SheafStructure K (Scheme.zariskiTopology.over X)}
    (A' B' : FixedCopyingModel names data) (f : A'.model ⟶ B'.model) :
    HasSharedIdentity names f ↔ FixedCopyingModel.FixesCarriers A' B' f := by
  constructor
  · intro h s
    obtain ⟨_, hs⟩ := h s
    exact hs
  · intro h s
    exact ⟨(A'.carrier_eq s).trans (B'.carrier_eq s).symm, h s⟩

/-- Composition of the original native arrows preserves the shared identity. -/
theorem comp {f : A ⟶ B} {g : B ⟶ C} (hf : HasSharedIdentity names f)
    (hg : HasSharedIdentity names g) : HasSharedIdentity names (f ≫ g) := by
  intro s
  obtain ⟨p, hp⟩ := hf s
  obtain ⟨q, hq⟩ := hg s
  refine ⟨p.trans q, ?_⟩
  change f.hom.onSort (names.val.onSort s) ≫ g.hom.onSort (names.val.onSort s) = _
  rw [hp, hq]
  exact eqToHom_trans _ _

/-- A native equality cell, including either direction of χ, fixes all named carriers. -/
theorem of_model_eq (e : A = B) : HasSharedIdentity names (eqToHom e) :=
  fun s =>
    ⟨congrArg (fun M : Models S X => M.obj.carrier (names.val.onSort s)) e,
      FixedCopyingModel.modelEq_onSort e (names.val.onSort s)⟩

/-- Coefficient restriction pulls back the equality-induced carrier identities. -/
theorem coefficient (f : Y ⟶ X) {g : A ⟶ B} (hg : HasSharedIdentity names g) :
    HasSharedIdentity names ((restrictCopyingCoefficients S f).map g) := by
  intro s
  obtain ⟨p, hp⟩ := hg s
  let P := Scheme.zariskiTopology.overMapPullback (Type u) f
  refine ⟨congrArg P.obj p, ?_⟩
  change P.map (g.hom.onSort (names.val.onSort s)) = _
  rw [hp]
  exact eqToHom_map P p

/-- Any translation whose sort map preserves the shared names keeps these identities. -/
theorem interpretation {right : Subsignature K T.signature}
    {i : Interpretation S T} (same : i.onSort ∘ names.val.onSort = right.val.onSort)
    {D E : Models T X} {g : D ⟶ E} (hg : HasSharedIdentity right g) :
    HasSharedIdentity names ((pullback i X).map g) := by
  intro s
  obtain ⟨p, hp⟩ := hg s
  have hs : i.onSort (names.val.onSort s) = right.val.onSort s := congrFun same s
  change ∃ e : D.obj.carrier (i.onSort (names.val.onSort s)) =
      E.obj.carrier (i.onSort (names.val.onSort s)),
    g.hom.onSort (i.onSort (names.val.onSort s)) = eqToHom e
  generalize i.onSort (names.val.onSort s) = t at hs ⊢
  cases hs
  exact ⟨p, hp⟩

/-- Identify the whole native functor before reading any of its shared carrier maps. -/
theorem of_functor_eq {left : Subsignature K T.signature}
    {F G : Models S X ⥤ Models T Y} (same : F = G) {g : A ⟶ B}
    (hg : HasSharedIdentity left (G.map g)) : HasSharedIdentity left (F.map g) := by
  cases same
  exact hg

end HasSharedIdentity
end SHIGURE.SemanticChanges.CopyingTheory
