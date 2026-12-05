import Formal.SHIGURE.Part1.ModelSemantics
import Formal.SHIGURE.Part2.Recovery.PresentationRestriction

/-! # Native set-model restriction and a literal interpretation square

The declaration functors are the existing Part I `Selected.modelRestriction`.
Their native-name description from Part II supplies the primitive readout;
the positive-formula comparison then proves equality on all models and maps.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

/-- Pulling along a context equality changes only the tuple's typed context. -/
private theorem assignmentPullCast {S : Type u} {X : S → Type u}
    {Γ Δ : List S} (same : Γ = Δ) (xs : Assignment X Δ) :
    HEq (xs.pull (Renaming.castContext same)) xs := by
  cases same
  exact heq_of_eq (Assignment.pull_id xs)

/-- Direct and double sort retyping retain the same original tuple. -/
private theorem assignmentDoubleToDirect {S T W : Type u} {X : W → Type u}
    {Γ : List S} (f : S → T) (g : T → W)
    (xs : Assignment (X ∘ g ∘ f) Γ) :
    HEq ((xs.mapSorts f).mapSorts g) (xs.mapSorts (g ∘ f)) :=
  (heq_of_eq (Assignment.mapSorts_comp_pull f g xs)).symm.trans
    (assignmentPullCast List.map_map (xs.mapSorts (g ∘ f)))

/-- Equal sort maps and the original carrier transport give the same retyped tuple. -/
private theorem assignmentMapSortsHEq {S W : Type u} {X : W → Type u}
    {Γ : List S} {f g : S → W} (same : f = g)
    {xs : Assignment (X ∘ f) Γ} {ys : Assignment (X ∘ g) Γ} (values : HEq xs ys) :
    HEq (xs.mapSorts f) (ys.mapSorts g) := by
  cases same
  exact heq_of_eq (congrArg (fun a : Assignment (X ∘ f) Γ => a.mapSorts f) (eq_of_heq values))

/-- A commuting square of sort maps compares the two successively retyped assignments. -/
private theorem assignmentDoubleMapHEq {S T V W : Type u} {X : W → Type u}
    {Γ : List S} (f : S → T) (g : T → W) (a : S → V) (b : V → W)
    (square : g ∘ f = b ∘ a)
    (xs : Assignment (X ∘ g ∘ f) Γ) (ys : Assignment (X ∘ b ∘ a) Γ)
    (values : HEq xs ys) :
    HEq ((xs.mapSorts f).mapSorts g) ((ys.mapSorts a).mapSorts b) :=
  (assignmentDoubleToDirect f g xs).trans
    ((assignmentMapSortsHEq square values).trans (assignmentDoubleToDirect a b ys).symm)

/-- Literal formula and tuple transports preserve the same satisfaction judgment. -/
private theorem formulaHoldsHEq {sig : Signature.{u}} (M : Structure sig)
    {Γ Δ : List sig.SortType} (contexts : Γ = Δ)
    {p : Formula sig Γ} {q : Formula sig Δ} (formulas : HEq p q)
    {xs : Assignment M.carrier Γ} {ys : Assignment M.carrier Δ} (values : HEq xs ys) :
    p.Holds M xs ↔ q.Holds M ys := by
  cases contexts
  have sameFormula : p = q := eq_of_heq formulas
  have sameValues : xs = ys := eq_of_heq values
  rw [sameFormula, sameValues]

/-- A native family of point maps commutes with transport of the retained sort index. -/
private theorem pointMapCast {S : Type u} {X Y : S → Type u}
    (maps : ∀ s, X s → Y s) {s t : S} (same : s = t) (x : X s) :
    maps s x = cast (congrArg Y same.symm) (maps t (cast (congrArg X same) x)) := by
  cases same
  rfl

/-- Literal translation squares generate the declaration-restriction square on
the actual Part I model categories and every structure-preserving arrow. -/
theorem model_context_square {P Q : PrimitivePresentation.{u}}
    {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
    (hU : U' ≤ U) (hV : V' ≤ V)
    (i : Interpretation (Selected.theory U) (Selected.theory V))
    (i' : Interpretation (Selected.theory U') (Selected.theory V'))
    (sorts : ∀ s, i.onSort ((Selected.namesOfLE hU).onSort s) =
      (Selected.namesOfLE hV).onSort (i'.onSort s))
    (retained : ∀ {Γ} (p : Formula (Selected.signature U') Γ),
      HEq (i.translation.formula ((Selected.namesOfLE hU).formula p))
        ((Selected.namesOfLE hV).formula (i'.translation.formula p))) :
    i.pullback ⋙ Selected.modelRestriction hU =
      Selected.modelRestriction hV ⋙ i'.pullback := by
  rw [← Copying.restrictNativePresentation_eq hU, ← Copying.restrictNativePresentation_eq hV]
  let n := Selected.namesOfLE hU
  let n' := Selected.namesOfLE hV
  have es : i.onSort ∘ n.onSort = n'.onSort ∘ i'.onSort := funext sorts
  let F := i.pullback ⋙ Copying.restrictNativePresentation hU
  let G := Copying.restrictNativePresentation hV ⋙ i'.pullback
  have objects (M : Model (Selected.theory V)) : F.obj M = G.obj M := by
    apply ObjectProperty.FullSubcategory.ext
    let A := (F.obj M).obj
    let B := (G.obj M).obj
    have carriers : A.carrier = B.carrier := congrArg (fun f => M.obj.carrier ∘ f) es
    apply Structure.eq_of_formula_holds_iff carriers
    intro Γ p xs
    let ys := cast (congrArg (fun X => Assignment X Γ) carriers) xs
    have contexts : (Γ.map n.onSort).map i.onSort = (Γ.map i'.onSort).map n'.onSort :=
      (List.map_map (f := n.onSort) (g := i.onSort) (l := Γ)).trans
        ((congrArg (fun f => Γ.map f) es).trans
          (List.map_map (f := i'.onSort) (g := n'.onSort) (l := Γ)).symm)
    have values := assignmentDoubleMapHEq n.onSort i.onSort i'.onSort n'.onSort es xs ys
      (cast_heq _ _).symm
    have left₁ := n.restrict_formula_iff (i.pullback.obj M).obj p xs
    let a : Assignment (fun s => M.obj.carrier (i.onSort (n.onSort s))) Γ := xs
    have left₂ := i.pullback_formula_iff M.obj M.property (n.formula p)
      (Assignment.mapSorts (X := fun s => M.obj.carrier (i.onSort s)) n.onSort a)
    let M' := (Copying.restrictNativePresentation hV).obj M
    have right₁ := i'.pullback_formula_iff M'.obj M'.property p ys
    have right₂ := n'.restrict_formula_iff M.obj (i'.translation.formula p) (ys.mapSorts i'.onSort)
    exact (left₁.trans left₂).trans
      ((formulaHoldsHEq M.obj contexts (retained p) values).trans (right₁.trans right₂).symm)
  refine CategoryTheory.Functor.ext objects ?_
  intro A B f
  apply Model.hom_ext
  intro s x
  simp only [Functor.comp_map, Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply]
  change f.hom.onSort (i.onSort (n.onSort s)) x =
    cast (congrArg B.obj.carrier (congrFun es s).symm)
      (f.hom.onSort (n'.onSort (i'.onSort s))
        (cast (congrArg A.obj.carrier (congrFun es s)) x))
  exact pointMapCast f.hom.onSort (congrFun es s) x

end SHIGURE.SemanticChanges.SetTheory
