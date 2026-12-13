import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientComponents
import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryContextState

/-! # Whole specified retained coefficient transport -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite

section
variable {I : Type*} [Category I] {F G : Iᵒᵖ ⥤ Cat} (α : F ⟶ G)
    (cell : ∀ {i l : I} (f : i ⟶ l),
      (F.map f.op).toFunctor ⋙ (α.app (op i)).toFunctor ≅
        (α.app (op l)).toFunctor ⋙ (G.map f.op).toFunctor)
    (cell_eq : ∀ {i l : I} (f : i ⟶ l),
      cell f = Cat.Hom.toNatIso (eqToIso (α.naturality f.op)))

include cell_eq

/-- The original map is the whole edge with its original row action and named cell. -/
private theorem ordinaryMap_as_cell {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y) :
    (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map H =
      (⟨H.base, (α.app (op X.base)).toFunctor.map H.fiber ≫ (cell H.base).hom.app Y.fiber⟩ :
        (⟨X.base, (α.app (op X.base)).toFunctor.obj X.fiber⟩ : TotalCategory G.toPseudoFunctor') ⟶
          ⟨Y.base, (α.app (op Y.base)).toFunctor.obj Y.fiber⟩) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simpa only [eqToHom_refl, Category.comp_id] using
    ordinaryContextState α H (cell H.base) (cell_eq H.base)

/-- Write the certified original cell directly into the ordinary total map. -/
def ordinaryMapWithCells : TotalCategory F.toPseudoFunctor' ⥤ TotalCategory G.toPseudoFunctor' where
  obj X := ⟨X.base, (α.app (op X.base)).toFunctor.obj X.fiber⟩
  map {X Y} H :=
    ⟨H.base, (α.app (op X.base)).toFunctor.map H.fiber ≫ (cell H.base).hom.app Y.fiber⟩
  map_id X :=
    (ordinaryMap_as_cell α (@cell) (@cell_eq) (𝟙 X)).symm.trans
      ((Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map_id X)
  map_comp H K :=
    (ordinaryMap_as_cell α (@cell) (@cell_eq) (H ≫ K)).symm.trans
      (((Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map_comp H K).trans
        (congrArg₂ (fun f g => f ≫ g) (ordinaryMap_as_cell α (@cell) (@cell_eq) H)
          (ordinaryMap_as_cell α (@cell) (@cell_eq) K)))

/-- The direct computation is the original CoGrothendieck functor on every whole edge. -/
theorem ordinaryMapWithCells_eq :
    ordinaryMapWithCells α (@cell) (@cell_eq) = Pseudofunctor.CoGrothendieck.map (ordinaryChange α) :=
  Functor.hext (fun _ => rfl)
    (fun _ _ H => heq_of_eq (ordinaryMap_as_cell α (@cell) (@cell_eq) H).symm)

end
end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)

section Coefficients
variable (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
  {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- actual fullJ係数輸送。Jやtarget独立モデル集合をR-legal subsetへ変更しない。 -/
def nativeTotalCoefficientChange : Total A U names kept trees keptRelations keptPartials R data.obj ⥤
    Total A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj :=
  NativeFixedReduct.ordinaryMapWithCells
    (nativeCoefficientRows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b)
    (fun {_ _} f => nativeCoefficientChi A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
      R data b f)
    (fun {_ _} f => nativeCoefficientChi_eq_row_cell A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R data b f)

/-- The direct total action is the CoGrothendieck image of the actual full retained row. -/
theorem nativeTotalCoefficientChange_eq :
    nativeTotalCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b =
      Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange
        (nativeCoefficientRows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b)) :=
  NativeFixedReduct.ordinaryMapWithCells_eq _ _ _

/-- Setting 7.1 total object rule. The specified coefficient functor changes the fixed diagram
within each fiber, keeping the theory index available for pullback. -/
theorem native_total_coefficient_base (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    ((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).obj X).base = X.base := rfl

/-- Setting 7.1 fiber rule. Use the selected presentation at the object's own index to compute its
specified scalar image after forgetting fixedness. -/
theorem native_total_coefficient_object (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    ((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).obj X).fiber.val =
      (Specified.coefficientChange (U.val X.base).selected b).obj X.fiber.val := rfl

/-- Setting 7.1 total arrow rule. The unchanged interpretation index selects the same pullback for
the state comparison after scalar extension. -/
theorem native_total_coefficient_Hbase {X Y : Total A U names kept trees keptRelations keptPartials R data.obj}
    (H : X ⟶ Y) :
    ((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).map H).base = H.base := rfl


end Coefficients

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
