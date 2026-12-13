import Formal.SHIGURE.Part3.ConstrainedChanges.NativeOriginalJointTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeContexts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalFibers
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationLocalDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalCoherence

/-! # Coefficient and context transport for native polynomial records

The comparison in Construction 8.8 uses the sheaf context family and its
coefficient maps. Framed affine models recover all original linear states.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory CategoryTheory.Bicategory SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor SHIGURE.PolynomialRealizations
open SheafContextFamilies LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe pj ph pu
universe nr nrh no noh

variable {J : Type pj} [Category.{ph} J] (D : SetTheory.ChosenInterpretations.{pu} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily}

/-- Equalities between the same four abstract Cat arrows determine their
native modification whenever the four original naturality cells are the
owning equality transports. The proof is performed before concrete rows occur. -/
private def polynomialContextSquareByEqualities
    {K : Type nr} [Category.{nrh} K]
    {F₀ F₁ F₂ F₃ : TheorySemantics.{nr,nrh,no,noh} K}
    (t : F₀ ⟶ F₁) (q : F₁ ⟶ F₃) (p : F₀ ⟶ F₂) (v : F₂ ⟶ F₃)
    (square : ∀ i, t.app i ≫ q.app i = p.app i ≫ v.app i)
    (tEq : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      F₀.map h ≫ t.app m = t.app i ≫ F₁.map h)
    (qEq : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      F₁.map h ≫ q.app m = q.app i ≫ F₃.map h)
    (pEq : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      F₀.map h ≫ p.app m = p.app i ≫ F₂.map h)
    (vEq : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      F₂.map h ≫ v.app m = v.app i ≫ F₃.map h)
    (tRead : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      (t.naturality h).hom = eqToHom (tEq h))
    (qRead : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      (q.naturality h).hom = eqToHom (qEq h))
    (pRead : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      (p.naturality h).hom = eqToHom (pEq h))
    (vRead : ∀ {i m : LocallyDiscrete Kᵒᵖ} (h : i ⟶ m),
      (v.naturality h).hom = eqToHom (vEq h)) : t ≫ q ≅ p ≫ v :=
  Pseudofunctor.StrongTrans.isoMk (fun i => eqToIso (square i)) (by
    intro i m h
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      tRead, qRead, pRead, vRead, Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- The native context arrow is the same actual chosen-context transformation
on every independent locally free model and every original sheaf Hom. -/
def polynomialNativeContext (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{pu}ᵒᵖ) :
    (chosenCoefficientFamily D V).obj ⟨X⟩ ⟶ (chosenCoefficientFamily D U).obj ⟨X⟩ :=
  (chosenContextFamily D X.unop).map (homOfLE inside).op.toLoc

/-- The original scheme/context functor square supplies the entire native
modification, retaining the same supported representative at each original index. -/
def polynomialContextScalarModification (inside : U ≤ V)
    {X Y : AlgebraicGeometry.Scheme.{pu}ᵒᵖ} (f : X ⟶ Y) :
    polynomialNativeContext D inside X ≫ (chosenCoefficientFamily D U).map f.toLoc ≅
      (chosenCoefficientFamily D V).map f.toLoc ≫ polynomialNativeContext D inside Y :=
  polynomialContextSquareByEqualities
    (polynomialNativeContext D inside X) ((chosenCoefficientFamily D U).map f.toLoc)
    ((chosenCoefficientFamily D V).map f.toLoc) (polynomialNativeContext D inside Y)
    (fun i => Cat.ext
      (polynomialChosenModeContextChange_scheme_square D inside X.unop f.unop i.as.unop))
    (fun {_ _} h => (chosenContextRows D X.unop).square (homOfLE inside).op h.as)
    (fun {_ _} h => (schemeRows.reindex (ContextFamilies.chosenTheory D U).op).square f h.as)
    (fun {_ _} h => (schemeRows.reindex (ContextFamilies.chosenTheory D V).op).square f h.as)
    (fun {_ _} h => (chosenContextRows D Y.unop).square (homOfLE inside).op h.as)
    (by intro i m h; rfl) (by intro i m h; rfl)
    (by intro i m h; rfl) (by intro i m h; rfl)

/-- The actual total functor is exactly the original G3 whole-mode context
restriction; no new model category or state action is introduced. -/
theorem polynomialNativeContext_total (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{pu}ᵒᵖ) :
    CoGrothendieck.map (polynomialNativeContext D inside X) =
      polynomialChosenModeContextChange D inside X.unop := rfl

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory CategoryTheory.Bicategory SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor SHIGURE.PolynomialRealizations
open SheafContextFamilies LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe pj ph pu
variable {J : Type pj} [Category.{ph} J] (D : SetTheory.ChosenInterpretations.{pu} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily}

/-- Reuse G3's original scheme unit at every original selected theory.
Only the existing component-to-whole constructor is applied here. -/
theorem polynomialContextNativeUnit (inside : U ≤ V) (X : AlgebraicGeometry.Scheme.{pu}ᵒᵖ) :
    NativeUnitSquare (polynomialNativeContext D inside X)
      ((chosenCoefficientFamily D V).map (𝟙 X).toLoc)
      ((chosenCoefficientFamily D U).map (𝟙 X).toLoc)
      ((chosenCoefficientFamily D V).mapId ⟨X⟩)
      ((chosenCoefficientFamily D U).mapId ⟨X⟩)
      (polynomialContextScalarModification D inside (𝟙 X)) := by
  apply nativeUnitSquareOfComponents
  intro i
  have unitV := assembledUnitHom
    (schemeRows.reindex (ContextFamilies.chosenTheory D V).op)
    (schemeRows.reindex_unitNatural (ContextFamilies.chosenTheory D V).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.chosenTheory D V).op scheme_comp_natural) X i
  have unitU := assembledUnitHom
    (schemeRows.reindex (ContextFamilies.chosenTheory D U).op)
    (schemeRows.reindex_unitNatural (ContextFamilies.chosenTheory D U).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.chosenTheory D U).op scheme_comp_natural) X i
  have cell : (polynomialContextScalarModification D inside (𝟙 X)).hom.as.app i =
      eqToHom (schemeRows.square (𝟙 X)
        ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
          (homOfLE (inside i.as.unop))).op) := rfl
  have original := catNativeUnitFromSquare
    (schemeRows.pull X ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
      (homOfLE (inside i.as.unop))).op)
    ((schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).map (𝟙 X).toLoc)
    ((schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).map (𝟙 X).toLoc)
    ((schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).mapId ⟨X⟩)
    ((schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).mapId ⟨X⟩)
    (schemeRows.square (𝟙 X) ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
      (homOfLE (inside i.as.unop))).op)
    (polynomialChosenModeContextChange_scheme_unit D inside X.unop i.as.unop)
  simpa only [NativeUnitComponent, unitV, unitU, cell] using original

/-- Read the same modification before specializing the coefficient arrow. -/
private theorem polynomialContextScalarComponentEq (inside : U ≤ V)
    {X Y : AlgebraicGeometry.Scheme.{pu}ᵒᵖ} (f : X ⟶ Y) (i : LocallyDiscrete Jᵒᵖ) :
    (polynomialContextScalarModification D inside f).hom.as.app i =
      eqToHom (schemeRows.square f
        ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
          (homOfLE (inside i.as.unop))).op) := rfl

/-- Reuse G3's arbitrary-scheme native tower at every original selected theory.
The same existing component assembly retains the actual inverse compositors. -/
theorem polynomialContextNativeTower (inside : U ≤ V)
    {X Y Z : AlgebraicGeometry.Scheme.{pu}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    NativeTowerSquare (polynomialNativeContext D inside X)
      (polynomialNativeContext D inside Y) (polynomialNativeContext D inside Z)
      ((chosenCoefficientFamily D V).map f.toLoc) ((chosenCoefficientFamily D V).map g.toLoc)
      ((chosenCoefficientFamily D V).map (f ≫ g).toLoc)
      ((chosenCoefficientFamily D U).map f.toLoc) ((chosenCoefficientFamily D U).map g.toLoc)
      ((chosenCoefficientFamily D U).map (f ≫ g).toLoc)
      ((chosenCoefficientFamily D V).mapComp f.toLoc g.toLoc).symm
      ((chosenCoefficientFamily D U).mapComp f.toLoc g.toLoc).symm
      (polynomialContextScalarModification D inside f)
      (polynomialContextScalarModification D inside g)
      (polynomialContextScalarModification D inside (f ≫ g)) := by
  apply nativeTowerSquareOfComponents
  intro i
  have towerV := assembledCompInvHom
    (schemeRows.reindex (ContextFamilies.chosenTheory D V).op)
    (schemeRows.reindex_unitNatural (ContextFamilies.chosenTheory D V).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.chosenTheory D V).op scheme_comp_natural) f g i
  have towerU := assembledCompInvHom
    (schemeRows.reindex (ContextFamilies.chosenTheory D U).op)
    (schemeRows.reindex_unitNatural (ContextFamilies.chosenTheory D U).op scheme_unit_natural)
    (schemeRows.reindex_compNatural (ContextFamilies.chosenTheory D U).op scheme_comp_natural) f g i
  have cellF := polynomialContextScalarComponentEq D inside f i
  have cellG := polynomialContextScalarComponentEq D inside g i
  have cellFG := polynomialContextScalarComponentEq D inside (f ≫ g) i
  let a := ((ContextFamilies.contextTheory (D.presentation i.as.unop)).map
    (homOfLE (inside i.as.unop))).op
  have original := @catNativeTowerFromSquare
    (A₀ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).obj ⟨X⟩)
    (A₁ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).obj ⟨Y⟩)
    (A₂ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).obj ⟨Z⟩)
    (B₀ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).obj ⟨X⟩)
    (B₁ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).obj ⟨Y⟩)
    (B₂ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).obj ⟨Z⟩)
    (t₀ := schemeRows.pull X a)
    (t₁ := schemeRows.pull Y a)
    (t₂ := schemeRows.pull Z a)
    (p₀ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).map f.toLoc)
    (p₁ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).map g.toLoc)
    (p₂ := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).map (f ≫ g).toLoc)
    (q₀ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).map f.toLoc)
    (q₁ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).map g.toLoc)
    (q₂ := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).map (f ≫ g).toLoc)
    (e₀ := schemeRows.square f a)
    (e₁ := schemeRows.square g a)
    (e₂ := schemeRows.square (f ≫ g) a)
    (σV := (schemeRows.coeff ((ContextFamilies.chosenTheory D V).op.obj i.as)).mapComp f.toLoc g.toLoc)
    (σU := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i.as)).mapComp f.toLoc g.toLoc)
    (composite := schemeRows.comp_square f g a)
    (original := polynomialChosenModeContextChange_scheme_tower D inside X.unop f.unop g.unop i.as.unop)
  simpa only [NativeTowerComponent, towerV, towerU, cellF, cellG, cellFG, a] using original

/-- Original supported interpretations and context inclusions generate the
whole polynomial coefficient/context comparison, without a family or coherence input. -/
def polynomialContextJointComparison (inside : U ≤ V) :
    FamilyComparison (totalCoefficientFamily (chosenCoefficientFamily D V))
      (totalCoefficientFamily (chosenCoefficientFamily D U)) :=
  nativeContextJointComparison (chosenCoefficientFamily D V) (chosenCoefficientFamily D U)
    (polynomialNativeContext D inside)
    (fun f => polynomialContextScalarModification D inside f)
    (polynomialContextNativeUnit D inside)
    (fun f g => polynomialContextNativeTower D inside f g)

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport

namespace SHIGURE.ConstrainedChanges.NativePolynomialConditional.RawFramed

open CategoryTheory AlgebraicGeometry SHIGURE.PolynomialRealizations

universe ru
variable {R : Type ru} [CommRing R] {S T : Theory.{ru}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
  (A : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
  (B : SheafPolynomialModel (Spec (.of R)) T n e.toSheaf)
  (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
  (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
  (i : Interpretation S T)

/-- The original raw all-algebra linear state and only its primitive equations
generate the same actual mode Hom through the completed G3 all-H equivalence.
The independent endpoint models and their original frames are retained. -/
def specRawModeHom
    (state : NaturalLinearStateFamily R i.onSort m n)
    (preserves : LinearPreservesAll i (SheafPolynomialModel.toSpecNaturalModel d A source)
      (SheafPolynomialModel.toSpecNaturalModel e B target) state) :
    LocallyFreePolynomialModels.ofBounded A ⟶
      (LocallyFreePolynomialModels.ofBounded B).interpretationPullback i :=
  (specFramedModeHomEquiv d e A B source target i).symm
    (naturalChangeHomEquiv i (SheafPolynomialModel.toSpecNaturalModel d A source)
      (SheafPolynomialModel.toSpecNaturalModel e B target) ⟨state, preserves⟩)

/-- Reading the generated actual Hom returns the whole original state family,
on every coefficient algebra; no coordinate or original shared carrier is lost. -/
theorem specRawModeHom_readout
    (state : NaturalLinearStateFamily R i.onSort m n)
    (preserves : LinearPreservesAll i (SheafPolynomialModel.toSpecNaturalModel d A source)
      (SheafPolynomialModel.toSpecNaturalModel e B target) state) :
    (specFramedModeHomEquiv d e A B source target i
      (specRawModeHom d e A B source target i state preserves)).val = state := by
  simp only [specRawModeHom, Equiv.apply_symm_apply, naturalChangeHomEquiv_val]

/-- Every independent actual Hom is recovered from its original raw state
and primitive equations, rather than defining the semantic side as an image. -/
theorem specRawModeHom_all
    (H : LocallyFreePolynomialModels.ofBounded A ⟶
      (LocallyFreePolynomialModels.ofBounded B).interpretationPullback i) :
    ∃ (state : NaturalLinearStateFamily R i.onSort m n)
      (preserves : LinearPreservesAll i (SheafPolynomialModel.toSpecNaturalModel d A source)
        (SheafPolynomialModel.toSpecNaturalModel e B target) state),
      specRawModeHom d e A B source target i state preserves = H := by
  let raw := (naturalChangeHomEquiv i (SheafPolynomialModel.toSpecNaturalModel d A source)
    (SheafPolynomialModel.toSpecNaturalModel e B target)).symm
      (specFramedModeHomEquiv d e A B source target i H)
  refine ⟨raw.val, raw.property, ?_⟩
  change (specFramedModeHomEquiv d e A B source target i).symm
    (naturalChangeHomEquiv i (SheafPolynomialModel.toSpecNaturalModel d A source)
      (SheafPolynomialModel.toSpecNaturalModel e B target) raw) = H
  dsimp only [raw]
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

end SHIGURE.ConstrainedChanges.NativePolynomialConditional.RawFramed
