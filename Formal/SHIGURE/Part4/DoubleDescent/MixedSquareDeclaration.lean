import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclRules
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsTransition

/-!
# Declaration descent for the two labels in Example 10.5

## Implementation notes

The sort `none` is common to both contexts. A private sort `some i`
distinguishes each patch without adding any operation or Law.
Repeating one context twice would leave the two patches equal.
Using the sheaf interpretation presheaf of Theorem 10.3 checks the
transition on every common subcontext, including the empty one.
A constant category on contexts would retain the sheaf even there.
-/

noncomputable section
namespace SHIGURE.MixedSquare.Example
open AlgebraicGeometry CategoryTheory DeclarationContext DeclFields

/-- The isolated sorts in Example 10.5 have no primitive symbols or Laws. -/
def isolated : PrimitivePresentation.{0} where
  signature := {
    SortType := Option Bool
    Total := Empty
    Rel := Empty
    Partial := Empty
    Quantity := Empty
    totalArity := Empty.elim
    relInputs := Empty.elim
    partialArity := Empty.elim
    quantityArity := Empty.elim }
  laws := ⟨Empty, Empty.elim, Empty.elim⟩
  derived i := nomatch i

/-- Each context of Example 10.5 retains the shared sort and its own private sort. -/
def context (i : Bool) : DeclarationContext isolated where
  declarations := {d | d = .sort none ∨ d = .sort (some i)}
  closed h := by
    rcases h with rfl | rfl <;> rw [Declaration.sort_dependencies] <;> exact Set.empty_subset _

/-- The two patches cover their union in the sense of Chapter 3. -/
def declarationCover : DeclarationCover (union context) where
  Index := Bool
  piece := context
  subset := le_union context
  covers h := h

/-- The first private sort distinguishes the two contexts of Example 10.5. -/
theorem contexts_ne : declarationCover.piece false ≠ declarationCover.piece true := by
  intro h
  have k : Declaration.sort (some false) ∈ (declarationCover.piece false).declarations :=
    Or.inr rfl
  rw [h] at k
  rcases k with k | k <;> cases k

/-- A common sort on which to evaluate every overlap map of Example 10.5. -/
theorem shared (i : Bool) : Declaration.sort none ∈ (declarationCover.piece i).declarations :=
  Or.inl rfl

variable (S : Scheme.{0})

/-- Put the two labels on all three isolated sorts. -/
private def allSorts :
    DeclFields.Model (SheafDecl.rules S isolated) (full isolated) where
  carrier _ _ := two S
  value d _ := by
    cases d with
    | sort _ => exact PUnit.unit
    | total f => exact nomatch f
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
    | law l => exact nomatch l

/-- The local interpretation of Example 10.5 on any subcontext. -/
def declarationModel (V : DeclarationContext isolated) :
    DeclFields.Model (SheafDecl.rules S isolated) V :=
  (res (SheafDecl.rules S isolated) (show V ≤ full isolated from fun _ _ => Set.mem_univ _)).obj
    (allSorts S)

/-- A map of labels acts on precisely the carriers retained on the overlap. -/
private def onLabels (V : DeclarationContext isolated) (f : two S ⟶ two S) :
    declarationModel S V ⟶ declarationModel S V where
  app _ _ := f
  pres d _ := by
    cases d with
    | sort _ => trivial
    | total g => exact nomatch g
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
    | law l => exact nomatch l

variable (e : two S ≅ two S)

/-- Use the prescribed identification from the second patch to the first,
and its inverse in the opposite direction, as in Example 10.5. -/
private def labelIso : Bool → Bool → (two S ≅ two S)
  | false, true => e
  | true, false => e.symm
  | _, _ => Iso.refl _

/-- Repeated indices in a declaration triple give either units or inverse pairs. -/
private theorem labelIso_comp (i j k : Bool) :
    (labelIso S e j k).hom ≫ (labelIso S e i j).hom = (labelIso S e i k).hom := by
  cases i <;> cases j <;> cases k <;> simp [labelIso]

/-- Transport the selected identification to the sheaf model on an overlap. -/
private def contextIso (V : DeclarationContext isolated) (i j : Bool) :
    declarationModel S V ≅ declarationModel S V where
  hom := onLabels S V (labelIso S e i j).hom
  inv := onLabels S V (labelIso S e i j).inv
  hom_inv_id := hom_ext fun _ _ => (labelIso S e i j).hom_inv_id
  inv_hom_id := hom_ext fun _ _ => (labelIso S e i j).inv_hom_id

/-- Example 10.5 satisfies Definition 10.2 over either open for any choice
of label identification, including the identity and the transposition. -/
def declarationData : Inclusion.Data (presheaf (SheafDecl.rules S isolated)) declarationCover.piece where
  obj i := declarationModel S (context i)
  iso i j V _ _ := contextIso S e V i j
  restrict i j _ W _ _ _ := by
    change 𝟙 _ ≫ (contextIso S e W i j).hom ≫ 𝟙 _ = (contextIso S e W i j).hom
    rw [Category.id_comp, Category.comp_id]
  unit i V _ := by
    change (contextIso S e V i i).hom = 𝟙 _
    apply hom_ext
    intro _ _
    change (labelIso S e i i).hom = 𝟙 _
    cases i <;> rfl
  cocycle i j k V _ _ _ := by
    change (contextIso S e V j k).hom ≫ (contextIso S e V i j).hom =
      (contextIso S e V i k).hom
    exact hom_ext fun _ _ => labelIso_comp S e i j k

/-- The declaration edge in (10.1) is the transition of the descent datum
evaluated on the actual shared sort. -/
def theta (i j : Bool) : two S ≅ two S :=
  transition (SheafDecl.rules S isolated) declarationCover (declarationData S e) none
    (i := i) (j := j) (shared i) (shared j)

/-- The edge from the second context to the first recovers the specified map. -/
theorem theta_false_true : theta S e false true = e := Iso.ext rfl

/-- The shared sort inherits the unit law of Definition 10.2. -/
theorem theta_self (i : Bool) : (theta S e i i).hom = 𝟙 (two S) :=
  transition_self (SheafDecl.rules S isolated) declarationCover (declarationData S e) none
    (i := i) (shared i)

/-- The shared sort inherits the triple cocycle of Definition 10.2. -/
theorem theta_comp (i j k : Bool) :
    (theta S e j k).hom ≫ (theta S e i j).hom = (theta S e i k).hom :=
  transition_comp (SheafDecl.rules S isolated) declarationCover (declarationData S e) none
    (i := i) (j := j) (l := k) (shared i) (shared j) (shared k)

end SHIGURE.MixedSquare.Example
