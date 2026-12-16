import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyFrames

/-! # Restricting and transporting finite splittings -/

noncomputable section
namespace SHIGURE.FiniteCopy
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S T : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

/-- Restrict a splitting without changing its open cover or the retained labels. -/
theorem restrict (a : V ≤ U) {X : Whole S U} (h : split (theory U) X) :
    split (theory V) (restrictDeclarations (namesOfLE a) X) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun i => ?_⟩
  obtain ⟨M, fin, ⟨e⟩⟩ := hC i
  exact ⟨(restrictNativePresentation a).obj M, fun s => fin (includeSort a s),
    ⟨(restrictDeclarationsFunctor (C.X i) (namesOfLE a)).mapIso e ≪≫
      restrictDeclarationsConstantIso (namesOfLE a) M.obj (C.X i)⟩⟩

/-- The same native witnesses work across an isomorphism. -/
theorem of_iso {L : Theory.{u}} {X Y : SheafStructure L.signature (Scheme.zariskiTopology.over S)}
    (e : X ≅ Y) (h : split L X) : split L Y := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun i => ?_⟩
  obtain ⟨M, fin, ⟨f⟩⟩ := hC i
  exact ⟨M, fin, ⟨(restrictStructureFunctor _ (C.f i)).mapIso e.symm ≪≫ f⟩⟩

/-- Compose the initial cover and the table covers, retaining the finite models. -/
theorem bind {L : Theory.{u}} {X : SheafStructure L.signature (Scheme.zariskiTopology.over S)}
    (C : Scheme.OpenCover.{u} S) (h : ∀ i, split L (restrictStructure (C.f i) X)) :
    split L X := by
  choose B hB using h
  refine ⟨C.bind B, ?_⟩
  rintro ⟨i, j⟩
  obtain ⟨M, fin, ⟨e⟩⟩ := hB i j
  exact ⟨M, fin, ⟨(eqToIso (restrictStructure_comp ((B i).f j) (C.f i) X)).symm ≪≫ e⟩⟩

end SHIGURE.FiniteCopy
