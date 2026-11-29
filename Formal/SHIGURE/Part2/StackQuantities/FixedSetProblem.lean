import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore
import Formal.SHIGURE.Part2.Quantities.Representation
import Formal.SHIGURE.Part2.Quotient.RepresentedSchemeFibers

/-! # Fixed-set data over the represented coefficient scheme

The original Chapter 5 quantity domains are constant set sheaves. Their
nullary operations name the same domain elements, and their written Laws
are translated to the primitive syntax without changing the scalar terms.
The identity atlas supplies a common splitting of these original inputs.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open SHIGURE.Quantities AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k] {sig : SHIGURE.Signature.{u}} {A : SHIGURE.Structure sig}

/-- The same locally constant labels on every slice test pull back by
identity on their actual local sections, since a slice-map preserves its domain. -/
private def constantSetPullbackIso {X Y : Scheme.{u}} (f : Y ⟶ X) (D : Type u) :
    (fppfTopology.overMapPullback (Type u) f).obj
      (⟨splitSetPresheaf X D, splitSetPresheaf_isSheaf X D⟩ : FppfSetCarrier X) ≅
      (⟨splitSetPresheaf Y D, splitSetPresheaf_isSheaf Y D⟩ : FppfSetCarrier Y) where
  hom := ⟨{ app := fun _ s => s, naturality := by intros; rfl }⟩
  inv := ⟨{ app := fun _ s => s, naturality := by intros; rfl }⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Fixed-set structures from Chapter 5, viewed over the represented base
Spec k. The original fixed quantity domains become constant set sheaves. -/
def fixedSetPrimitiveStructure (L : Presentation k A) :
    PrimitiveStructureOnStack (StackGeometry.representedScheme (Spec (CommRingCat.of k))) k where
  ModuleSort := PEmpty
  SetSort := L.Quantity
  linearSignature := {
    Symbol := PEmpty
    source := PEmpty.elim
    target := PEmpty.elim }
  setSignature := {
    Symbol := L.Coordinate
    arity _ := 0
    input _ := Fin.elim0
    output x := x.1 }
  moduleCarrier := PEmpty.elim
  setCarrier T j := ⟨splitSetPresheaf T.base (L.Domain j), splitSetPresheaf_isSheaf _ _⟩
  setTransition f j := (constantSetPullbackIso f.base (L.Domain j)).hom
  operation _ _ o := PEmpty.elim o
  setOperation _ o := ⟨{
    app U _ := LocallyConstant.const U.unop.left o.2
    naturality := by intros; rfl }⟩
  baseMap T := T.fiber.down.as

/-- Translate the actual Chapter 5 scalar terms to the primitive AST.
Fixed domain elements are nullary primitive set operations. -/
def fixedSetQuantityProblem (L : Presentation k A) :
    StackQuantityProblem (fixedSetPrimitiveStructure L) := by
  let Q : QuantitySignature k (fixedSetPrimitiveStructure L).ModuleSort
      (fixedSetPrimitiveStructure L).SetSort (fixedSetPrimitiveStructure L).linearSignature := {
    Quantity := L.Quantity
    type q := {
      relations := .sum PEmpty PEmpty.elim
      generators := .freeSet q
      differential := .zero _ _ } }
  let V : LawInputs (fixedSetPrimitiveStructure L).ModuleSort
      (fixedSetPrimitiveStructure L).SetSort := {
    moduleArity := 0
    moduleType := fun i => Fin.elim0 i
    setArity := 0
    setType := fun i => Fin.elim0 i }
  let translate : Expression k L.Coordinate →
      ScalarLawTerm (fixedSetPrimitiveStructure L).setSignature V Q := by
    intro t
    induction t with
    | scalar a => exact .scalar a
    | quantity x => exact .quantity x.1 (.setGenerator
        (SetInputTerm.primitive (τ := (fixedSetPrimitiveStructure L).setSignature)
          (V := V) x (fun i => Fin.elim0 i)))
    | add t t' ht ht' => exact .add ht ht'
    | neg t ht => exact .neg ht
    | mul t t' ht ht' => exact .mul ht ht'
  refine {
    quantities := Q
    laws := {
      Law := Σ l, L.Input l
      inputs _ := V
      left l := translate (L.left l.1 l.2)
      right l := translate (L.right l.1 l.2) }
    allowedInputSheaf T _ :=
      ⟨splitSetPresheaf T.base PUnit, splitSetPresheaf_isSheaf _ _⟩
    allowedInputMap _ _ := Limits.Pi.lift (fun i => Fin.elim0 i)
    allowedInputTransition f _ := (constantSetPullbackIso f.base PUnit).hom }

/-- The translated primitive data satisfy the original structural requirements. -/
theorem fixedSetQuantityProblem_valid (L : Presentation k A) : (fixedSetQuantityProblem L).Valid := by
  refine ⟨⟨(fun s => PEmpty.elim s), ?_⟩, (fun _ {_ _} _ _ _ o => PEmpty.elim o), ?_,
    ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro T T' f j
    change IsIso (constantSetPullbackIso f.base (L.Domain j)).hom
    infer_instance
  · intro T T' f o
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    apply LocallyConstant.ext
    intro x
    rfl
  · intro T j
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    rfl
  · intro T₀ T₁ T₂ f g j
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    rfl
  · intro T T' f
    change f.base ≫ T.fiber.down.as = T'.fiber.down.as
    have e : T'.fiber.down ⟶ Discrete.mk (f.base ≫ T.fiber.down.as) := f.fiber
    exact (Discrete.eq_of_hom e).symm
  · intro T l
    constructor
    intro Z g h _
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U s
    apply LocallyConstant.ext
    intro x
    exact Subsingleton.elim _ _
  · intro T T' f l
    change IsIso (constantSetPullbackIso f.base PUnit).hom
    infer_instance
  · intro T T' f l
    apply Limits.Pi.hom_ext
    intro i
    exact Fin.elim0 i

/-- Identity atlas and the common constant-set splitting for Chapter 5. -/
def fixedSetSplittingAtlas (L : Presentation k A) : CommonSplittingAtlas (fixedSetQuantityProblem L) := by
  let X := Spec (CommRingCat.of k)
  let cover : FppfCover.{u,u} X := {
    I₀ := PUnit.{u+1}
    X _ := X
    f _ := 𝟙 X
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨PUnit.unit, x, rfl⟩, fun _ => ⟨inferInstance, inferInstance⟩⟩ }
  exact {
    chart := X
    point := ULift.up (Discrete.mk (𝟙 X))
    cover := cover
    splitting _ := {
      Label := L.Domain
      split _ := Iso.refl _
      setMap o _ := o.2 }
    lawSplitting _ := { allowedLabels _ := Set.univ } }

/-- The specified constant-set splitting preserves the original nullary
operations attached to the Chapter 5 domain elements. -/
theorem fixedSetSplittingAtlas_operations (L : Presentation k A)
    (i : (fixedSetSplittingAtlas L).cover.I₀) :
    ((fixedSetSplittingAtlas L).splitting i).PreservesOperations := by
  intro o
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U s
  apply LocallyConstant.ext
  intro x
  rfl

/-- The empty set-input tuple has the prescribed full allowed subset;
the original PUnit carrier and its unique tuple agree as actual sheaves. -/
theorem fixedSetSplittingAtlas_inputs (L : Presentation k A)
    (i : (fixedSetSplittingAtlas L).cover.I₀) :
    ((fixedSetSplittingAtlas L).lawSplitting i).PreservesInputs := by
  intro l
  let T := CoGrothendieck.domainCartesianLift (fixedSetSplittingAtlas L).point
    ((fixedSetSplittingAtlas L).cover.f i)
  let d := (fixedSetSplittingAtlas L).lawSplitting i
  let Label := {x // x ∈ d.allowedLabels l}
  let e : PUnit.{u+1} ≃ Label := {
    toFun _ := ⟨fun j => Fin.elim0 j, Set.mem_univ _⟩
    invFun _ := PUnit.unit
    left_inv _ := rfl
    right_inv x := by
      apply Subtype.ext
      funext j
      exact Fin.elim0 j }
  let eP : splitSetPresheaf T.base PUnit.{u+1} ≅ splitSetPresheaf T.base Label := {
    hom := { app U l := l.map e, naturality := by intros; rfl }
    inv := { app U l := l.map e.symm, naturality := by intros; rfl }
    hom_inv_id := by
      apply NatTrans.ext
      funext U s
      apply LocallyConstant.ext
      intro x
      exact e.left_inv ((show LocallyConstant U.unop.left PUnit.{u+1} from s) x)
    inv_hom_id := by
      apply NatTrans.ext
      funext U s
      apply LocallyConstant.ext
      intro x
      exact e.right_inv ((show LocallyConstant U.unop.left Label from s) x) }
  refine ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso eP, ?_⟩
  apply Limits.Pi.hom_ext
  intro j
  exact Fin.elim0 j

/-- The identity test point of the represented base Spec k. -/
def fixedSetBasePoint :
    (StackGeometry.representedScheme (Spec (CommRingCat.of k))).obj
      (.mk (op (Spec (CommRingCat.of k)))) := ULift.up (Discrete.mk (𝟙 _))

/-- The fixed-set identity atlas satisfies Definition 6.9 for arbitrary
small quantity domains, using its actual represented test fibers. -/
theorem fixedSetSplittingAtlas_valid (L : Presentation k A) :
    (fixedSetSplittingAtlas L).IsValid := by
  refine ⟨StackGeometry.representedScheme_isStack _, ?_, ?_,
    fixedSetSplittingAtlas_operations L, fixedSetSplittingAtlas_inputs L⟩
  · intro T
    exact StackGeometry.representedScheme_isGroupoid _ _
  · exact StackGeometry.representedIdentityPoint_fppf _

end SHIGURE.StackQuantities
