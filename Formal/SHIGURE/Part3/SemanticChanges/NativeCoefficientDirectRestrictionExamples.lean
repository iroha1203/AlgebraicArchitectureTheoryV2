import Formal.SHIGURE.Part3.SemanticChanges.NativeTranslationPredicateExamples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedDirectRestriction
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# An effective coefficient interchange on native models

The coefficient diagram is the walking arrow represented by the integer
inclusion into the rationals. The theory diagram has two copies of the
presentation with two sorts and two named nullary operations. Its generator
interprets each symbol by itself. The coefficient arrow sends each model
to its Cartesian square. Choosing the two orders of the factors at the
theory endpoints gives a nonidentity interchange on the generator.

## Implementation notes

All functions on a carrier are doubled coordinatewise. Model maps must
also preserve the named constants. The interchange exchanges the factors
of the doubled model, so both the coefficient functor and its comparison
act on the original primitive declarations.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCoefficientDirectRestrictionExamples

open NativeCartesian
open PrimitiveIndexedDirectRestriction

/-- The two endpoints of the diagram of coefficient rings. -/
inductive ScalarStage where
  | integer
  | rational

/-- Identities and the coefficient generator. -/
inductive ScalarArrow : ScalarStage → ScalarStage → Type where
  | refl (i) : ScalarArrow i i
  | inclusion : ScalarArrow .integer .rational

/-- Composition in the walking arrow. -/
private def chain : ScalarArrow i j → ScalarArrow j k → ScalarArrow i k
  | .refl _, g => g
  | .inclusion, .refl _ => .inclusion

/-- The walking category of the specified diagram of rings. -/
instance : Category ScalarStage where
  Hom := ScalarArrow
  id := .refl
  comp := chain
  id_comp := by intros; rfl
  comp_id := by intro i j f; cases f <;> rfl
  assoc := by intro i j k l f g h; cases f <;> cases g <;> cases h <;> rfl

/-- The actual ring at either coefficient stage. -/
def scalarRing : ScalarStage → CommRingCat
  | .integer => CommRingCat.of ℤ
  | .rational => CommRingCat.of ℚ

/-- Interpret the walking coefficient arrow by the actual map from integers to rationals. -/
def scalarDiagram : ScalarStage ⥤ CommRingCat where
  obj := scalarRing
  map f := match f with
    | .refl _ => 𝟙 _
    | .inclusion => CommRingCat.ofHom (Int.castRingHom ℚ)
  map_id _ := rfl
  map_comp f g := by
    cases f <;> cases g <;> rfl

/-- The actual category of all native models and constant-preserving maps. -/
abbrev Models := (rule Examples.theory).Category

/-- Both constants of the doubled model are the corresponding diagonal pairs. -/
def doubled (A : Models) : Models :=
  let M : Model Examples.theory := A
  ⟨{ carrier := fun s => M.obj.carrier s × M.obj.carrier s
     total := fun n _ => (M.obj.total n .empty, M.obj.total n .empty)
     relation := fun n => nomatch n
     partialDomain := fun n => nomatch n
     partialValue := fun n => nomatch n
     quantity := fun n => nomatch n }, fun n => nomatch n⟩

/-- Every native morphism acts independently on the two factors. -/
def doubleMap {A B : Models} (f : A ⟶ B) : doubled A ⟶ doubled B :=
  ⟨fun s => ↾(Prod.map (f.val s) (f.val s)), {
    total n := by
      apply ConcreteCategory.hom_ext (C := Type)
      intro xs
      have h := (toModelHom (T := Examples.theory) f).hom.total_comm n Assignment.empty
      rw [Assignment.map_empty] at h
      exact congrArg (fun z => (z, z)) h
    relation n := nomatch n
    partialOp n := nomatch n
    quantity n := nomatch n }⟩

/-- Cartesian squaring as a functor on the model category, including noninvertible maps. -/
def square : Models ⥤ Models where
  obj := doubled
  map := doubleMap
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The permutation of the two factors preserves both actual nullary operations. -/
def swap (A : Models) : doubled A ⟶ doubled A :=
  ⟨fun _ => ↾Prod.swap, {
    total _ := rfl
    relation n := nomatch n
    partialOp n := nomatch n
    quantity n := nomatch n }⟩

/-- The factor swap is a natural automorphism of Cartesian squaring. -/
def symmetry : square ≅ square :=
  NatIso.ofComponents (fun A => {
    hom := swap A
    inv := swap A
    hom_inv_id := Subtype.ext rfl
    inv_hom_id := Subtype.ext rfl }) (fun _ => Subtype.ext rfl)

/-- Two presentations with the same named constants, related by their identity interpretation. -/
abbrev semantics : TheorySemantics.{0,0,1,0} (Fin 2) :=
  ((Functor.const (Fin 2)ᵒᵖ).obj (Cat.of Models)).toPseudoFunctor'

/-- Order the factors identically at theory zero, and exchange them at theory one. -/
def gauge (i : Fin 2) : square ≅ square :=
  if i = 0 then Iso.refl _ else symmetry

/-- Changing coefficient across the integer inclusion, for all theory morphisms.
The middle factor order cancels under composition of two theory arrows. -/
def change : semantics ⟶ semantics where
  app _ := square.toCatHom
  naturality {i j} _ := Cat.Hom.isoMk (gauge j.as.unop ≪≫ (gauge i.as.unop).symm)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have e : θ = 𝟙 _ := Subsingleton.elim _ _
    subst θ
    simp
  naturality_id i := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    change ((gauge i.as.unop).hom.app A ≫ (gauge i.as.unop).inv.app A) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp {i j k} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    change ((gauge k.as.unop).hom.app A ≫ (gauge i.as.unop).inv.app A) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ ((gauge k.as.unop).hom.app A ≫ (gauge j.as.unop).inv.app A) ≫
        𝟙 _ ≫ ((gauge j.as.unop).hom.app A ≫ (gauge i.as.unop).inv.app A) ≫ 𝟙 _
    simp [Category.assoc]

/-- The identity ring arrows and the actual coefficient generator act on theory semantics. -/
private def action : ScalarArrow i j → (semantics ⟶ semantics)
  | .refl _ => 𝟙 _
  | .inclusion => change

/-- The coefficient compositor for the three possible pairs of stages. -/
private def compositor : (f : ScalarArrow i j) → (g : ScalarArrow j k) →
    action (chain f g) ≅ action f ≫ action g
  | .refl _, g => (λ_ (action g)).symm
  | .inclusion, .refl _ => (ρ_ change).symm

/-- The coherent coefficient diagram represented on rings by `scalarDiagram`.
Its associativity and unit equations reduce to the bicategory unitors. -/
def family : CoefficientTheoryFamily ScalarStage (Fin 2) :=
  LocallyDiscrete.mkPseudofunctor (fun _ => semantics) (fun f => action f)
    (fun _ => Iso.refl _) (fun f g => compositor f g)
    (by intro i j k l f g h; cases f <;> cases g <;> cases h <;>
        apply Pseudofunctor.StrongTrans.homCategory.ext <;> intro T <;>
        apply Cat.Hom₂.ext <;> apply NatTrans.ext <;> funext A <;> rfl)
    (by intro i j f; cases f <;> dsimp [compositor, action, chain] <;> bicategory)
    (by intro i j f; cases f <;> dsimp [compositor, action, chain] <;> bicategory)

/-- The only generator of the theory walking arrow. -/
def theoryArrow : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- Carrier coordinates of the constant theory diagram are literal at both sorts. -/
def chart : Carriers (Cat.of Type) semantics where
  SortName _ := Bool
  read _ := PrimitiveDirectRestriction.ruleCarriers (rule Examples.theory)
  faithful _ := ⟨fun h => Subtype.ext h⟩
  sort _ := id
  pull _ := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

/-- The dependent carrier action of the integer inclusion doubles each supplied
function. Its agreement with the actual model functor holds on every model arrow. -/
def coefficient : Coefficient chart chart (family.map (show ScalarStage.integer ⟶ ScalarStage.rational from ScalarArrow.inclusion).toLoc) where
  names _ := Equiv.refl _
  onHom _ _ _ f := ↾(Prod.map f f)
  map_carrier _ _ := rfl

/-- At the generating coefficient and theory arrows the specified model comparison
reverses two unequal points of the native Bool carrier. -/
theorem interchange_exchanges_points :
    ((interchange change theoryArrow).hom.app (Examples.model false)).val false (false, true) =
      (true, false) := rfl

/-- Direct change of an arbitrary independent symbol applies its carrier map
twice and then interchanges the outputs, at either named sort. -/
theorem raw_component (A B : Models) (H : Family chart theoryArrow A B) (s : Bool)
    (x y : (rule Examples.theory).carrier A s) :
    (coefficient.raw theoryArrow A B H s) (x,y) = (H s y, H s x) := rfl

/-- The directly changed carrier-image object has the same nonidentity interchange,
even for the identity input family at the chosen native Bool model. -/
theorem symbol_exchanges_points :
    let A : Models := Examples.model false
    let H : Image chart theoryArrow A A := ⟨values chart theoryArrow (𝟙 A), 𝟙 A, rfl⟩
    (coefficient.symbols theoryArrow A A H).val false (false,true) = (true,false) := rfl

/-- The shared signature is empty, so the two declared sorts are both variable. -/
private def emptySignature : Signature :=
  ⟨Empty, Empty, Empty, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

/-- The unique name assignment out of the empty signature. -/
private def emptyNames : SignatureNames emptySignature Examples.signature where
  onSort := Empty.elim
  onTotal := Empty.elim
  onRel := Empty.elim
  onPartial := Empty.elim
  onQuantity := Empty.elim
  totalArity n := nomatch n
  relInputs n := nomatch n
  partialArity n := nomatch n
  quantityArity n := nomatch n

/-- Both endpoint signatures use the same empty shared declarations. -/
def shared : SharedSignature Examples.signature Examples.signature :=
  ⟨emptySignature, emptyNames, emptyNames⟩

/-- Identity interpretation respects all shared names of this presentation. -/
theorem fixes : shared.FixesSorts id := fun n => nomatch n

/-- No variable carrier is identified between independent endpoints. -/
theorem fixed : NamedFixedCarrierAgreement (rule Examples.theory) (rule Examples.theory) shared :=
  fun _ _ n => nomatch n

/-- The two identity programs denote their named constants in every target model. -/
private theorem literalValue (B : Models) (n : Bool) (xs : Assignment
    (show Model Examples.theory from B).obj.carrier []) :
    ((inputs Examples.theory Examples.theory id).diagram (evaluation Examples.theory)
      (programs (Interpretation.identity Examples.theory)) B).total n xs =
      (show Model Examples.theory from B).obj.total n xs := by
  let M : Model Examples.theory := B
  let i := Interpretation.identity Examples.theory
  let t := i.translation.operation (.total n)
  let ys := xs.mapSorts i.onSort
  have ev := Interpretation.evaluates_definedValue M.obj t ys
    ((i.total n).sound M.obj M.property ys True.intro)
  obtain ⟨a, _, graph⟩ := (Term.evaluates_app_iff (sig := Examples.signature) (.total n)
    (fun j => .var (j.mapSorts id)) M.obj ys _).mp ev
  exact (((M.obj.graph_total_iff n a _).mp graph).symm).trans
    (congrArg (M.obj.total n) (Assignment.ext (fun v => nomatch v)))

/-- Every native map satisfies the six written clauses for the chosen representative.
The total clause evaluates both actual named nullary terms. -/
private theorem written_of_map {A B : Models} (g : A ⟶ B) :
    WrittenComparisonEquations (rule Examples.theory) (rule Examples.theory) id shared fixes fixed
      (inputs Examples.theory Examples.theory id) (evaluation Examples.theory)
      (programs (Interpretation.identity Examples.theory)) ⟨A,B,fun s => g.val s.val⟩ := by
  let r := rule Examples.theory
  let x : ReindexedSymbolData r r id shared := ⟨A,B,fun s => g.val s.val⟩
  have read : (fun s => writtenComparisonComponent r r id shared fixes fixed x s) = g.val := by
    funext s
    exact writtenComparisonComponent_variable r r id shared fixes fixed x
      ⟨s, fun ⟨n, _⟩ => nomatch n⟩
  constructor
  · change EvaluatedDiagramEquations r (primitiveAt r A) _ (fun s =>
      writtenComparisonComponent r r id shared fixes fixed x s)
    rw [read]
    refine { total := ?_
             relation := fun n => nomatch n
             domain := fun n => nomatch n
             partialValue := fun n => nomatch n
             quantity := fun n => nomatch n }
    intro n
    apply ConcreteCategory.hom_ext (C := Type)
    intro xs
    exact ((toModelHom (T := Examples.theory) g).hom.total_comm n xs).trans
      (literalValue B n _).symm
  · rintro n ⟨e, _⟩
    exact nomatch e

/-- For every original model map, its directly changed variable symbols satisfy
the actual six equations on the squared endpoints, including both translated constants. -/
theorem changed_written_equations (A B : Models) (g : A ⟶ B) :
    WrittenComparisonEquations (rule Examples.theory) (rule Examples.theory) id shared fixes fixed
      (inputs Examples.theory Examples.theory id) (evaluation Examples.theory)
      (programs (Interpretation.identity Examples.theory))
      ⟨doubled A,doubled B,fun s => coefficient.raw theoryArrow A B
        (values chart theoryArrow g) s.val⟩ :=
  written_of_map (square.map g ≫ (interchange change theoryArrow).hom.app B)

/-- All changing-theory comparison squares of this concrete coefficient action
commute with semantic readout for the represented integer inclusion. -/
def coefficientReadout : coefficient.functor ⋙ (mode chart).readout ≅
    (mode chart).readout ⋙ mapChanges (Pseudofunctor.CoGrothendieck.map change) :=
  coefficient.readout

end SHIGURE.SemanticChanges.NativeCoefficientDirectRestrictionExamples
