import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTranslationDiagrams
import Formal.SHIGURE.Part1.Interpretation
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Cartesian inputs of native models

The input of a primitive is the Part I assignment to its ordered context.
Renaming sorts acts on these assignments by the original variable positions.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

variable {K J : Type u}

/-- Apply the indicated carrier function to each occurrence in an assignment. -/
private def assignmentInputs (Γ : List K) : (K → Type u) ⥤ Type u where
  obj A := Assignment A Γ
  map f := ↾fun x => x.map (fun s => f s)
  map_id _ := by ext x s i; rfl
  map_comp _ _ := rfl

/-- Take a product over the positions, allowing two occurrences of one sort. -/
private def positionInputs (I : Type u) : (I → Type u) ⥤ Type u where
  obj A := (i : I) → A i
  map f := ↾fun x i => f i (x i)

/-- Assignments are products of the carriers at the specified positions. -/
private def positionEquiv (A : K → Type u) (Γ : List K) :
    Assignment A Γ ≃ ((i : (s : K) × Var Γ s) → A i.1) where
  toFun x i := x i.2
  invFun x := ⟨fun {s} i => x ⟨s,i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The unit has the unique assignment to the empty context. -/
private def emptyEquiv (A : K → Type u) : Assignment A [] ≃ PUnit.{u+1} where
  toFun _ := .unit
  invFun _ := .empty
  left_inv x := (Assignment.eq_empty x).symm
  right_inv _ := rfl

/-- Split an assignment at its first position. -/
private def splitEquiv (A : K → Type u) (s : K) (Γ : List K) :
    Assignment A (s :: Γ) ≃ A s × Assignment A Γ where
  toFun x := (x.head, x.tail)
  invFun p := .cons p.1 p.2
  left_inv := Assignment.cons_head_tail
  right_inv _ := rfl

/-- The singleton assignment consists of its one carrier element. -/
private def unaryEquiv (A : K → Type u) (s : K) : Assignment A [s] ≃ A s where
  toFun := Assignment.head
  invFun x := .cons x .empty
  left_inv x := by
    rw [← Assignment.eq_empty x.tail]
    exact Assignment.cons_head_tail x
  right_inv _ := rfl

/-- Represent a native predicate by the inclusion of its actual subtype. -/
def predicateMono {X : Type u} (p : Set X) : MonoOver X :=
  let i : (↥p : Type u) ⟶ X := ↾Subtype.val
  letI : Mono i := (mono_iff_injective i).mpr Subtype.val_injective
  MonoOver.mk i

/-- The empty assignment is naturally the constant Cartesian unit. -/
private def emptyIso (K : Type u) : assignmentInputs ([] : List K) ≅
    (Functor.const (K → Type u)).obj (PUnit.{u+1} : Type u) :=
  NatIso.ofComponents (fun A => (emptyEquiv A).toIso) (fun _ => rfl)

/-- The Cartesian rule displays the primitive maps of the native Part I model. -/
def rule (T : Theory.{u}) : StructureRule.{u,u,u+1,u+1,u,u+1} T.signature (Cat.of (Type u)) (Model T) where
  carrier M := M.obj.carrier
  Ambient := Cat.of (Type u)
  view := 𝟭 _
  view_faithful := inferInstanceAs (𝟭 (Type u)).Faithful
  input := assignmentInputs
  positionalInput Γ := positionInputs ((s : T.signature.SortType) × Var Γ s)
  inputIso Γ := NatIso.ofComponents (fun A => (positionEquiv A Γ).toIso) (fun _ => rfl)
  unaryIso s := NatIso.ofComponents (fun A => (unaryEquiv A s).toIso) (fun _ => rfl)
  monoidal := inferInstanceAs (MonoidalCategory (Type u))
  fullInput := assignmentInputs
  fullInput_nil := emptyIso _
  fullInput_cons s Γ := NatIso.ofComponents (fun A => (splitEquiv A s Γ).toIso) (fun _ => rfl)
  multipleInputComparison s t Γ := 𝟙 (assignmentInputs (s :: t :: Γ))
  multipleInputComparison_epi _ _ _ _ := inferInstanceAs (Epi (𝟙 _))
  pointObject := PUnit
  pointUnit := Iso.refl _
  nullaryInput := (emptyIso _).symm
  total M f := ↾(M.obj.total f)
  relation M r := predicateMono (M.obj.relation r)
  domain M p := predicateMono (M.obj.partialDomain p)
  partialValue M p := ↾(M.obj.partialValue p)
  quantity M q := ↾(M.obj.quantity q)

/-- Map each coordinate to its translated sort without changing its position. -/
private def renameEquiv (σ : K → J) (A : J → Type u) (Γ : List K) :
    Assignment (A ∘ σ) Γ ≃ Assignment A (Γ.map σ) where
  toFun := Assignment.mapSorts σ
  invFun y := ⟨fun i => y (i.mapSorts σ)⟩
  left_inv _ := Assignment.ext (fun i => Assignment.mapSorts_apply _ _ i)
  right_inv _ := Assignment.ext_mapSorts σ (fun i => Assignment.mapSorts_apply _ _ i)

/-- In the Cartesian presentation the full input has precisely the original assignments. -/
private theorem inputComparison_apply (T : Theory.{u}) (Γ : List T.signature.SortType)
    (A : T.signature.SortType → Type u) (x : Assignment A Γ) :
    ((rule T).inputComparison Γ).app A x = x := by
  cases Γ with
  | nil => exact (Assignment.eq_empty _).trans (Assignment.eq_empty x).symm
  | cons s Γ =>
    cases Γ with
    | nil =>
      apply Assignment.ext
      intro t i
      cases i with
      | here => rfl
      | there i => exact nomatch i
    | cons t Γ => rfl

/-- Transporting a Cartesian word along a tail equality keeps its head. -/
private theorem cast_word_cons (T : Theory.{u}) (X : Type u) {xs ys : List (Type u)}
    (e : xs = ys) (x : X) (w : orderedCarrierWord (rule T) xs) :
    (eqToHom (congrArg (orderedCarrierWord (rule T)) (congrArg (List.cons X) e)) :
      orderedCarrierWord (rule T) (X :: xs) ⟶ _) (x, w) =
      (x, (eqToHom (congrArg (orderedCarrierWord (rule T)) e)) w) := by
  cases e
  rfl

/-- Packing a Cartesian word into an assignment commutes with retyping its positions. -/
private theorem rename_word (S T : Theory.{u}) (σ : S.signature.SortType → T.signature.SortType)
    (A : T.signature.SortType → Type u) (Γ : List S.signature.SortType)
    (w : orderedCarrierWord (rule S) (Γ.map (A ∘ σ))) :
    (((orderedFullInput (rule S) (A ∘ σ) Γ).inv w).mapSorts σ) =
      (orderedFullInput (rule T) A (Γ.map σ)).inv
        ((eqToHom (congrArg (orderedCarrierWord (rule S))
          (List.map_map (f := σ) (g := A) (l := Γ)).symm)) w) := by
  induction Γ with
  | nil => exact (Assignment.eq_empty _).trans (Assignment.eq_empty _).symm
  | cons s Γ ih =>
    obtain ⟨x, w⟩ := w
    change (Assignment.cons (X := A ∘ σ) (s := s) (Γ := Γ) x
      ((orderedFullInput (rule S) (A ∘ σ) Γ).inv w)).mapSorts σ =
      (orderedFullInput (rule T) A (σ s :: Γ.map σ)).inv _
    rw [Assignment.mapSorts_cons, ih]
    rw [cast_word_cons S (A (σ s)) (List.map_map (f := σ) (g := A) (l := Γ)).symm x w]
    rfl

/-- The native comparison computes on the ordered full word for every sort map. -/
def inputs (S T : Theory.{u}) (σ : S.signature.SortType → T.signature.SortType) :
    WrittenInputComparison (rule S) (rule T) σ where
  sameFrame := rfl
  input Γ A := (renameEquiv σ A Γ).toIso
  ordered Γ A := by
    apply ConcreteCategory.hom_ext (C := Type u)
    intro w
    change (((rule S).inputComparison Γ).app (A ∘ σ)
      ((orderedFullInput (rule S) (A ∘ σ) Γ).inv w)).mapSorts σ =
      ((rule T).inputComparison (Γ.map σ)).app A ((orderedFullInput (rule T) A (Γ.map σ)).inv _)
    rw [inputComparison_apply, inputComparison_apply]
    exact rename_word S T σ A Γ w

end SHIGURE.SemanticChanges.NativeCartesian
