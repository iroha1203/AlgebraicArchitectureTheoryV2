import Formal.SHIGURE.Part3.SemanticChanges.SupportedPrimitiveInputs
import Formal.SHIGURE.Part2.Realizations.TensorMode
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Supported unary inputs with an unused tensor quotient

The same two-sort module rule is used at both endpoints. Every declared
primitive is unary and is interpreted by its identity operation. Retyping
both sorts to the first one therefore has a supported input comparison.
The unused profile consisting of the two distinct sorts uses its tensor
input, while the repeated first sort has the zero module as quotient input.
Over a nonzero coefficient ring these unused inputs cannot be isomorphic.

Implementation notes: full inputs remain the original tensors, and only one
binary interpreted input is replaced. The zero quotient is natural and epi.
No tensor comparison is assumed for that unused profile.
-/

open CategoryTheory
open scoped MonoidalCategory TensorProduct

universe u v w t h d

namespace SHIGURE.SemanticChanges.SupportedInputExamples

noncomputable section

/-- Two sorts, each carrying its own unary identity declaration. -/
def signature : Signature where
  SortType := Bool
  Total := Bool
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity s := ⟨[s], s⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

variable (k : Type) [CommRing k]

/-- The unmodified tensor rule provides the original frame and full inputs.
Its total maps are replaced by unary identities in the final rule. -/
private def baseRule : StructureRule signature (Cat.of (ModuleCat k)) (Bool → ModuleCat k) :=
  tensorPrimitiveRule k signature
    (fun A => { carrier := A, total := fun _ => 0, quantity := fun q => nomatch q })
    (fun _ r => nomatch r) (fun _ p => nomatch p) (fun _ p => nomatch p)

/-- The zero module used as the quotient of the unused repeated profile. -/
private def zeroModule : ModuleCat k := ModuleCat.of k PUnit

/-- The chosen zero module has just one element. -/
private instance zeroModule_subsingleton : Subsingleton (zeroModule k) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The full tensor has its unique natural map to the zero module. -/
private def zeroQuotient (Γ : List Bool) :
    (baseRule k).fullInput Γ ⟶ (Functor.const _).obj (zeroModule k) where
  app _ := ModuleCat.ofHom 0
  naturality {_ _} _ := by
    apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim (α := PUnit) _ _

/-- Only the unused repeated binary profile has a different interpreted input. -/
private def inputs (Γ : List Bool) : (Bool → ModuleCat k) ⥤ ModuleCat k :=
  if Γ = [false, false] then (Functor.const _).obj (zeroModule k) else (baseRule k).input Γ

/-- The same quotient is made on independently specified variable positions. -/
private def positionInputs (Γ : List Bool) :
    (((s : Bool) × Var Γ s) → ModuleCat k) ⥤ ModuleCat k :=
  if Γ = [false, false] then (Functor.const _).obj (zeroModule k)
    else (baseRule k).positionalInput Γ

/-- Position selection commutes with the zero quotient and with the original tensor. -/
private def inputPositionIso (Γ : List Bool) :
    inputs k Γ ≅ Pi.comap (fun _ : Bool => ModuleCat k)
      (fun i : (s : Bool) × Var Γ s => i.1) ⋙ positionInputs k Γ := by
  classical
  by_cases h : Γ = [false, false]
  · simp only [inputs, positionInputs, if_pos h]
    exact Iso.refl _
  · simpa only [inputs, positionInputs, if_neg h] using (baseRule k).inputIso Γ

/-- Unary profiles keep the original tensor input, hence its carrier identification. -/
private def unaryIso (s : Bool) :
    inputs k [s] ≅ Pi.eval (fun _ : Bool => ModuleCat k) s ⋙ (baseRule k).view := by
  classical
  simpa [inputs] using (baseRule k).unaryIso s

/-- The full input maps to zero only at the designated repeated binary profile.
The target is changed by an actual identity isomorphism of functors. -/
private def quotientMap (s t : Bool) (Γ : List Bool) :
    (baseRule k).fullInput (s :: t :: Γ) ⟶ inputs k (s :: t :: Γ) :=
  if h : s :: t :: Γ = [false, false] then
    zeroQuotient k (s :: t :: Γ) ≫ eqToHom (by simp only [inputs, if_pos h]; rfl)
  else
    eqToHom (by simp only [inputs, if_neg h]; rfl)

/-- The full tensor maps surjectively to the specified zero module. -/
private theorem zeroQuotient_epi (Γ : List Bool) (A : Bool → ModuleCat k) :
    Epi ((zeroQuotient k Γ).app A) := by
  apply (ModuleCat.epi_iff_surjective (R := k) _).mpr
  intro y
  exact ⟨0, Subsingleton.elim (α := PUnit) _ _⟩

/-- Composing the quotient with its target identification preserves epimorphy. -/
private theorem quotientMap_epi (s t : Bool) (Γ : List Bool) (A : Bool → ModuleCat k) :
    Epi ((quotientMap k s t Γ).app A) := by
  by_cases h : s :: t :: Γ = [false, false]
  · simp only [quotientMap, dif_pos h, NatTrans.comp_app]
    letI := zeroQuotient_epi k (s :: t :: Γ) A
    infer_instance
  · simp only [quotientMap, dif_neg h]
    infer_instance

/-- A module realization with genuine unary identity primitives and one unused
binary quotient. Full inputs and all carrier maps retain the tensor frame. -/
def rule : StructureRule signature (Cat.of (ModuleCat k)) (Bool → ModuleCat k) where
  carrier := id
  Ambient := (baseRule k).Ambient
  view := (baseRule k).view
  view_faithful := (baseRule k).view_faithful
  input := inputs k
  positionalInput := positionInputs k
  inputIso := inputPositionIso k
  unaryIso := unaryIso k
  monoidal := (baseRule k).monoidal
  fullInput := (baseRule k).fullInput
  fullInput_nil := (baseRule k).fullInput_nil
  fullInput_cons := (baseRule k).fullInput_cons
  multipleInputComparison := quotientMap k
  multipleInputComparison_epi := quotientMap_epi k
  pointObject := (baseRule k).pointObject
  pointUnit := (baseRule k).pointUnit
  nullaryInput := by
    classical
    simpa [inputs] using (baseRule k).nullaryInput
  total A s := (unaryIso k s).hom.app A
  relation _ r := nomatch r
  domain _ p := nomatch p
  partialValue _ p := nomatch p
  quantity _ q := nomatch q

/-- The declaration support of this rule consists exactly of singleton profiles. -/
theorem declProfile_iff (Γ : List Bool) : DeclProfile signature Γ ↔ ∃ s : Bool, [s] = Γ := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact h
    · obtain ⟨r, _⟩ := h
      exact nomatch r
    · obtain ⟨p, _⟩ := h
      exact nomatch p
    · obtain ⟨q, _⟩ := h
      exact nomatch q
  · rintro ⟨s, rfl⟩
    exact DeclProfile.total (S := signature) s

/-- No binary input profile is demanded by the supported interface. -/
theorem not_declProfile_binary (s t : Bool) : ¬ DeclProfile signature [s, t] := by
  intro h
  obtain ⟨a, ha⟩ := (declProfile_iff [s, t]).mp h
  have hn := congrArg List.length ha
  simp at hn

/-- Retype both declared sorts to the first sort. -/
def collapse (_ : Bool) : Bool := false

/-- The ordered presentation at a unary profile is the right unitor followed
by the inverse of the rule's own unary input identification. -/
private theorem ordered_unary {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
    (r : StructureRule.{u,v,w,t,h,d} S C O) (A : S.SortType → C) (s : S.SortType) :
    letI := r.monoidal
    orderedInputPresentation r [s] A ≫ (r.unaryIso s).hom.app A =
      (ρ_ (r.view.obj (A s))).hom := by
  letI := r.monoidal
  change (((Iso.refl _ ⊗ᵢ r.fullInput_nil.app A).inv ≫ (r.fullInput_cons s []).inv.app A) ≫
      (((r.fullInput_cons s []).hom.app A ≫
        ((Iso.refl _ ⊗ᵢ r.fullInput_nil.app A).hom ≫
          (ρ_ (r.view.obj (A s))).hom)) ≫
            (r.unaryIso s).inv.app A)) ≫ (r.unaryIso s).hom.app A = _
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The comparison on a declared unary input uses the two actual carrier identifications. -/
private def unaryComparison (B : Bool → ModuleCat k) (s : Bool) :
    ((rule k).input [s]).obj (B ∘ collapse) ≅ ((rule k).input [false]).obj B :=
  ((rule k).unaryIso s).app (B ∘ collapse) ≪≫ (((rule k).unaryIso false).app B).symm

/-- Unary ordered comparison is proved with an abstract rule, so its
proof does not expand the concrete module realization. -/
private theorem unary_collapse_ordered {C : Cat.{v,w}} {O : Type t}
    (r : StructureRule.{0,v,w,t,h,d} signature C O) (B : Bool → C) (s : Bool) :
    orderedInputPresentation r [s] (B ∘ collapse) ≫
      (((r.unaryIso s).app (B ∘ collapse)).hom ≫
        ((r.unaryIso false).app B).inv) = orderedInputPresentation r [false] B := by
  apply (cancel_mono (((r.unaryIso false).app B).hom)).mp
  simp only [Category.assoc, Iso.inv_hom_id]
  calc
    _ = orderedInputPresentation r [s] (B ∘ collapse) ≫
        ((r.unaryIso s).app (B ∘ collapse)).hom :=
      congrArg (fun f => orderedInputPresentation r [s] (B ∘ collapse) ≫ f)
        (Category.comp_id (((r.unaryIso s).app (B ∘ collapse)).hom))
    _ = _ := (ordered_unary r (B ∘ collapse) s).trans
      (ordered_unary r B false).symm

/-- Unary identifications compute the same ordered word; the binary quotient
plays no role in this equation. -/
private theorem unaryComparison_ordered (B : Bool → ModuleCat k) (s : Bool) :
    orderedInputPresentation (rule k) [s] (B ∘ collapse) ≫
      (unaryComparison k B s).hom = orderedInputPresentation (rule k) [false] B :=
  unary_collapse_ordered (rule k) B s

/-- The supported interface accepts this same-rule translation on every
actual module assignment, using only the declared unary comparisons. -/
def supported : SupportedInputComparison (rule k) (rule k) collapse where
  sameFrame := rfl
  input B Γ h := by
    cases Γ with
    | nil =>
      exfalso
      obtain ⟨s, hs⟩ := (declProfile_iff []).mp h
      cases hs
    | cons s Γ =>
      cases Γ with
      | nil => exact unaryComparison k B s
      | cons t Γ =>
        exfalso
        obtain ⟨a, ha⟩ := (declProfile_iff (s :: t :: Γ)).mp h
        exact False.elim (by cases (List.cons.inj ha).2)
  ordered B Γ h := by
    cases Γ with
    | nil =>
      exfalso
      obtain ⟨s, hs⟩ := (declProfile_iff []).mp h
      cases hs
    | cons s Γ =>
      cases Γ with
      | nil =>
        simpa only [List.map_cons, List.map_nil, collapse, PrimitiveRuleFrame.castFunctor,
          Functor.id_obj, Functor.id_map, eqToHom_refl, Category.id_comp] using
          unaryComparison_ordered k B s
      | cons t Γ =>
        exfalso
        obtain ⟨a, ha⟩ := (declProfile_iff (s :: t :: Γ)).mp h
        exact False.elim (by cases (List.cons.inj ha).2)

/-- All primitive preservation equations are the naturality of unary input
identification, so every family of linear maps is permitted. -/
theorem preserves (A B : Bool → ModuleCat k) (f : ∀ s, A s ⟶ B s) :
    (rule k).Preserves f where
  total s := ((rule k).input_map_unary s f).symm
  relation r := nomatch r
  partialOp p := nomatch p
  quantity q := nomatch q

/-- The actual pullback copies the first module and the first linear map to
both sorts. The object and arrow actions use the same sort translation. -/
def pull : (rule k).Category ⥤ (rule k).Category where
  obj B := B ∘ collapse
  map f := ⟨fun s => f.val (collapse s), preserves k _ _ _⟩
  map_id _ := Subtype.ext (funext fun _ => rfl)
  map_comp _ _ := Subtype.ext (funext fun _ => rfl)

/-- The small term language has exactly unary identity terms. No compound
semantic evaluator is asserted by this input-profile example. -/
def language : PrimitiveProgramLanguage signature where
  Term Γ s := PLift (Γ = [s])
  Predicate _ := PEmpty
  Guarded _ _ := PEmpty
  total _ := ⟨rfl⟩
  quantity q := nomatch q
  relation r := nomatch r
  domain p := nomatch p
  partialValue p := nomatch p

/-- Evaluate the unary identity term by the rule's actual unary identity. -/
def evaluation : TargetProgramEvaluation (rule k) language where
  term B {Γ s} e := by
    change PLift (Γ = [s]) at e
    obtain ⟨h⟩ := e
    subst Γ
    exact (rule k).total B s
  predicate _ {_} p := PEmpty.elim p
  guarded _ {_ _} {_} e := PEmpty.elim e
  total_eval _ _ := rfl
  quantity_eval _ q := nomatch q
  relation_eval _ r := nomatch r
  domain_eval _ p := nomatch p
  guarded_eval _ p := nomatch p

/-- Each source unary identity is replaced by the target unary identity of
its translated sort, retaining an actually used input profile. -/
def programs : WrittenPrimitivePrograms (S := signature) language collapse where
  total _ := ⟨rfl⟩
  quantity q := nomatch q
  relation r := nomatch r
  domain p := nomatch p
  partialValue p := nomatch p

/-- Transporting a value out of and back into an input is the original
value; this calculation is independent of any realization rule. -/
private theorem cancel_input_transport {D : Cat.{h,d}} {X Y Z : D} (i : X ≅ Y)
    (f : Z ⟶ Y) : (f ≫ i.inv) ≫ i.hom ≫ 𝟙 Y = f := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The new supported diagram reads each translated unary primitive as the
identity operation on the pulled carrier. -/
theorem diagram_total_identity (B : Bool → ModuleCat k) (s : Bool) :
    ((supported k).diagram (evaluation k) programs B).total s =
      ((rule k).unaryIso s).hom.app (B ∘ collapse) := by
  exact cancel_input_transport (((rule k).unaryIso false).app B)
    (((rule k).unaryIso s).hom.app (B ∘ collapse))

/-- The same-rule pullback satisfies primitive agreement through the new
supported interface on every actual assignment of modules. -/
def agreement : SupportedPrimitivePullbackAgreement
    (rule k) (rule k) collapse (supported k) (evaluation k) (pull k)
    (fun _ _ => rfl) programs := by
  intro B
  exact {
    total := fun s => (diagram_total_identity k B s).symm
    relation r := nomatch r
    domain p := nomatch p
    partialValue p := nomatch p
    quantity q := nomatch q }

/-- At the unused distinct-sort binary profile the actual input is nonzero,
whereas its translated repeated-sort input is zero. -/
theorem unused_binary_not_isomorphic [Nontrivial k] :
    IsEmpty ((((rule k).input [false, true]).obj
        ((fun _ => ModuleCat.of k k) ∘ collapse)) ≅
      (((rule k).input ([false, true].map collapse)).obj
        (fun _ => ModuleCat.of k k))) := by
  constructor
  intro i
  change ModuleCat.of k
      (TensorRealization.InputTensor k (fun _ : Bool => ModuleCat.of k k) [false, true]) ≅
        zeroModule k at i
  letI : Fintype (TensorPosition [false, true]) := Fintype.ofFinite _
  let z := PiTensorProduct.tprod k
    (fun _ : TensorPosition [false, true] => (1 : k))
  have hz : z = 0 := i.toLinearEquiv.injective (Subsingleton.elim _ _)
  let m := PiTensorProduct.lift
    (MultilinearMap.mkPiAlgebra k (TensorPosition [false, true]) k)
  have hm := congrArg m hz
  exact one_ne_zero (by
    simpa only [m, z, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply,
      Finset.prod_const_one, map_zero] using hm)

/-- The earlier all-profile comparison would require the impossible unused
binary isomorphism, although the supported comparison and agreement exist. -/
theorem not_writtenInputComparison [Nontrivial k] :
    ¬ Nonempty (WrittenInputComparison (rule k) (rule k) collapse) := by
  rintro ⟨D⟩
  exact (unused_binary_not_isomorphic k).false
    (D.input [false, true] (fun _ => ModuleCat.of k k))

end

end SHIGURE.SemanticChanges.SupportedInputExamples
