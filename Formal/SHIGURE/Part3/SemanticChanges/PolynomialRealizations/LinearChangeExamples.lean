import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearPrimitiveBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.DegenerateModelExamples

/-! # Actual linear changes, fixed sorts, and finite-field points

Theorem 7.8 requires identity on the fixed parameter and observation-value
sorts in addition to primitive preservation. The all-sort zero family below
separates these conditions on the actual nonlinear model. Example 7.10(b)
is realized by two independent unary models over `ZMod 2`: their primitive
functions agree at all base-field inputs and disagree at a polynomial input.

## Implementation notes

Natural primitives and linear families are supplied before any coefficient
extraction. All preservation statements use the original Part I models and
the all-algebra predicate. Rank zero and the zero coefficient ring use the
same predicate, without nonzero or nonempty hypotheses.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.LinearChangeExamples

open CategoryTheory SemanticChanges MvPolynomial

/-- Convert an actual model map to identity-interpretation preservation;
this helper retains the independently specified carrier family. -/
private theorem preserves_identity_of_modelHom {T : Theory.{0}} {A B : Model T}
    (H : CarrierMaps (Interpretation.identity T) A B) (f : A ⟶ B)
    (same : ∀ s x, f.hom.onSort s x = H s x) :
    PrimitivePreserves (Interpretation.identity T) A B H := by
  apply (PrimitiveModelMap.preserves_iff_exists_modelHom H).2
  let h : A ⟶ (Interpretation.identity T).pullback.obj B :=
    f ≫ eqToHom (congrArg (fun F : Model T ⥤ Model T => F.obj B)
      (Interpretation.pullback_identity T).symm)
  refine ⟨h, ?_⟩
  intro s x
  simpa only [h, Model.comp_apply, Model.eqToHom_apply] using same s x

/-- An independent natural linear zero family on all three actual sorts. -/
def zeroFamily : NaturalLinearStateFamily ℤ
    (Interpretation.identity ActualModelExamples.theory).onSort (fun _ => 1) (fun _ => 1) :=
  fun _ => { app := fun _ _ _ => 0
             naturality := fun f _ _ => map_zero f }

/-- Carrier readout of the zero family, used to test the fixed-sort condition. -/
theorem zeroFamily_apply (S : Type) [CommRing S] [Algebra ℤ S]
    (s : ActualModelExamples.SortName) (x : Fin 1 → S) (j : Fin 1) :
    zeroFamily.app S s x j = 0 := rfl

/-- All original nonlinear primitives preserve the all-sort zero family. -/
theorem zeroFamily_preserves : LinearPreservesAll
    (Interpretation.identity ActualModelExamples.theory)
    ActualModelExamples.model ActualModelExamples.model zeroFamily := by
  intro S inst alg
  let f : ActualModelExamples.model.evaluate S ⟶ ActualModelExamples.model.evaluate S :=
    ObjectProperty.homMk {
      onSort := zeroFamily.app S
      total_comm := fun op xs => by
        funext j
        cases op with
        | mix => change (0 : S) = 0 ^ 2 + 0; simp
        | zero => rfl
        | observe => change (0 : S) = 0 ^ 2; simp
      relation_mem := fun r => nomatch r
      partial_mem := fun p => nomatch p
      partial_comm := fun p => nomatch p
      quantity_comm := fun q xs => by
        funext j
        change (0 : S) = 0 ^ 2
        simp }
  exact preserves_identity_of_modelHom (T := ActualModelExamples.theory)
    (A := ActualModelExamples.model.evaluate S) (B := ActualModelExamples.model.evaluate S)
    (zeroFamily.app S) f (fun _ _ => rfl)

/-- The primitive-preserving family fails identity at an actual parameter input. -/
theorem zeroFamily_parameter_ne_identity :
    zeroFamily.app ℤ .parameter (fun _ => 1) 0 ≠ (1 : ℤ) := by
  change (0 : ℤ) ≠ 1
  decide

/-- The primitive-preserving family also fails identity at an actual value input. -/
theorem zeroFamily_value_ne_identity :
    zeroFamily.app ℤ .value (fun _ => 1) 0 ≠ (1 : ℤ) := by
  change (0 : ℤ) ≠ 1
  decide

/-- One rank-one sort with a unary total primitive, for Example 7.10(b). -/
def unarySignature : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[()], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The unary signature for the finite-field calculation in Example 7.10 has no relations to
preserve. -/
instance : IsEmpty unarySignature.Rel := ⟨fun r => nomatch r⟩
/-- The signature used for Example 7.10 has a single total operation and no partial symbols. -/
instance : IsEmpty unarySignature.Partial := ⟨fun p => nomatch p⟩

/-- No Laws constrain the independent square and identity primitive choices. -/
def unaryTheory : Theory.{0} := ⟨unarySignature, Empty, fun name => nomatch name⟩

/-- The unary theory inherits the empty relation type, so the square and identity models of Example
7.10 need no relation data. -/
instance : IsEmpty unaryTheory.signature.Rel := ⟨fun r => nomatch r⟩
/-- The unary theory has no partial operations, so the comparison in Example 7.10 tests the total
operation on every input. -/
instance : IsEmpty unaryTheory.signature.Partial := ⟨fun p => nomatch p⟩

/-- The square primitive is an independently defined natural semantic function. -/
def squareNatural : NaturalStructure (ZMod 2) unarySignature (fun _ => 1) where
  total _ :=
    { app := fun _ _ _ x _ => x ⟨⟨(), .here⟩, 0⟩ ^ 2
      naturality := fun f _ _ => map_pow f _ _ }
  quantity q := nomatch q

/-- The identity primitive is supplied separately on every coefficient algebra. -/
def identityNatural : NaturalStructure (ZMod 2) unarySignature (fun _ => 1) where
  total _ :=
    { app := fun _ _ _ x _ => x ⟨⟨(), .here⟩, 0⟩
      naturality := fun _ _ _ => rfl }
  quantity q := nomatch q

/-- The square primitive defines an actual Part I model on every algebra. -/
def squareModel : NaturalModel (ZMod 2) unaryTheory (fun _ => 1) :=
  ⟨squareNatural, fun _ _ _ name => nomatch name⟩

/-- The independent identity primitive defines a second actual Part I model. -/
def identityModel : NaturalModel (ZMod 2) unaryTheory (fun _ => 1) :=
  ⟨identityNatural, fun _ _ _ name => nomatch name⟩

/-- The test is an actual unary primitive term in the original syntax. -/
def unaryTerm : Term unarySignature [()] () :=
  Term.app (sig := unarySignature) (.total ())
    (Term.argsCons (sig := unarySignature) (Γ := [()]) (.var .here) Term.argsNil)

/-- Reading the actual term in the square model gives the square of its input. -/
theorem unaryTerm_square_totalValue (S : Type) [CommRing S] [Algebra (ZMod 2) S]
    (x : S) : unaryTerm.totalValue (squareModel.evaluate S).obj
      (Assignment.cons (fun _ => x) Assignment.empty) 0 = x ^ 2 := rfl

/-- Reading the same term in the independent identity model gives its input. -/
theorem unaryTerm_identity_totalValue (S : Type) [CommRing S] [Algebra (ZMod 2) S]
    (x : S) : unaryTerm.totalValue (identityModel.evaluate S).obj
      (Assignment.cons (fun _ => x) Assignment.empty) 0 = x := rfl

/-- Every base-field input satisfies the primitive equation for identity carriers.
The quantification here is deliberately over the base field alone. -/
theorem identity_preserves_baseField : PrimitivePreserves
    (Interpretation.identity unaryTheory) (squareModel.evaluate (ZMod 2))
    (identityModel.evaluate (ZMod 2))
    ((identityLinearStateFamily (ZMod 2) (fun _ => 1)).app (ZMod 2)) := by
  let f : squareModel.evaluate (ZMod 2) ⟶ identityModel.evaluate (ZMod 2) :=
    ObjectProperty.homMk {
      onSort := fun _ x => x
      total_comm := fun op xs => by
        funext j
        change (xs .here 0) ^ 2 = xs .here 0
        exact (by decide : ∀ x : ZMod 2, x ^ 2 = x) _
      relation_mem := fun r => nomatch r
      partial_mem := fun p => nomatch p
      partial_comm := fun p => nomatch p
      quantity_comm := fun q => nomatch q }
  exact preserves_identity_of_modelHom _ f (fun _ _ => rfl)

/-- The polynomial input `X` separates the two primitive functions. -/
theorem X_square_ne_X : (X () : MvPolynomial Unit (ZMod 2)) ^ 2 ≠ X () := by
  intro same
  have coefficient := congrArg (coeff (Finsupp.single () 2)) same
  have distinct : Finsupp.single () 1 ≠ Finsupp.single () 2 := by
    intro equal
    apply (by decide : (1 : ℕ) ≠ 2)
    simpa only [Finsupp.single_eq_same] using congrArg (fun p : Unit →₀ ℕ => p ()) equal
  simp only [coeff_X_pow, coeff_X', if_neg distinct] at coefficient
  exact one_ne_zero coefficient

/-- The actual term readouts already disagree at the polynomial-algebra input. -/
theorem unaryTerm_polynomial_input_ne :
    unaryTerm.totalValue (squareModel.evaluate (MvPolynomial Unit (ZMod 2))).obj
        (Assignment.cons (fun _ => X ()) Assignment.empty) 0 ≠
      unaryTerm.totalValue (identityModel.evaluate (MvPolynomial Unit (ZMod 2))).obj
        (Assignment.cons (fun _ => X ()) Assignment.empty) 0 := X_square_ne_X

/-- Base-field preservation does not imply preservation over all coefficient algebras. -/
theorem identity_not_preserves_all : ¬ LinearPreservesAll
    (Interpretation.identity unaryTheory) squareModel identityModel
    (identityLinearStateFamily (ZMod 2) (fun _ => 1)) := by
  intro preserves
  let S := MvPolynomial Unit (ZMod 2)
  let h := (preserves S).toModelHom
  let f : squareModel.evaluate S ⟶ identityModel.evaluate S :=
    h ≫ eqToHom (congrArg (fun F : Model unaryTheory ⥤ Model unaryTheory =>
      F.obj (identityModel.evaluate S)) (Interpretation.pullback_identity unaryTheory))
  have readout (x : Fin 1 → S) : f.hom.onSort () x = x := by
    simp only [f, Model.comp_apply, Model.eqToHom_apply]
    rfl
  let xs : Assignment (squareModel.evaluate S).obj.carrier [()] :=
    Assignment.cons (fun _ => X ()) Assignment.empty
  have equation := congrArg (fun x : Fin 1 → S => x 0) (f.hom.total_comm () xs)
  change f.hom.onSort () (fun _ => (X () : S) ^ 2) 0 =
    f.hom.onSort () (fun _ => (X () : S)) 0 at equation
  rw [readout, readout] at equation
  exact X_square_ne_X equation

/-- Rank-zero carriers satisfy the same all-algebra predicate for every linear family. -/
theorem zeroRank_preserves (R : Type) [CommRing R]
    (H : NaturalLinearStateFamily R
      (Interpretation.identity DegenerateModelExamples.zeroRankTheory).onSort
      (fun _ => 0) (fun _ => 0)) :
    LinearPreservesAll (Interpretation.identity DegenerateModelExamples.zeroRankTheory)
      (DegenerateModelExamples.zeroRankModel R) (DegenerateModelExamples.zeroRankModel R) H := by
  intro S inst alg
  let f : (DegenerateModelExamples.zeroRankModel R).evaluate S ⟶
      (DegenerateModelExamples.zeroRankModel R).evaluate S :=
    ObjectProperty.homMk {
      onSort := H.app S
      total_comm := fun _ _ => by funext j; exact Fin.elim0 j
      relation_mem := fun r => nomatch r
      partial_mem := fun p => nomatch p
      partial_comm := fun p => nomatch p
      quantity_comm := fun _ _ => by funext j; exact Fin.elim0 j }
  exact preserves_identity_of_modelHom _ f (fun _ _ => rfl)

/-- A zero coefficient ring forces every coefficient algebra to have one element. -/
private theorem zeroRingAlgebra_subsingleton (S : Type) [CommRing S] [Algebra (ZMod 1) S] :
    Subsingleton S := by
  apply subsingleton_of_zero_eq_one
  calc
    (0 : S) = algebraMap (ZMod 1) S 0 := (map_zero _).symm
    _ = algebraMap (ZMod 1) S 1 := congrArg (algebraMap (ZMod 1) S) (Subsingleton.elim _ _)
    _ = 1 := map_one _

/-- The same all-algebra predicate accepts a rank-one model over the zero ring,
including its nullary total and quantity primitives, for every linear family. -/
theorem zeroRing_preserves
    (H : NaturalLinearStateFamily (ZMod 1)
      (Interpretation.identity DegenerateModelExamples.nullaryTheory).onSort
      (fun _ => 1) (fun _ => 1)) :
    LinearPreservesAll (Interpretation.identity DegenerateModelExamples.nullaryTheory)
      (DegenerateModelExamples.nullaryModel (ZMod 1) 1)
      (DegenerateModelExamples.nullaryModel (ZMod 1) 1) H := by
  intro S inst alg
  letI : Subsingleton S := zeroRingAlgebra_subsingleton S
  let f : (DegenerateModelExamples.nullaryModel (ZMod 1) 1).evaluate S ⟶
      (DegenerateModelExamples.nullaryModel (ZMod 1) 1).evaluate S :=
    ObjectProperty.homMk {
      onSort := H.app S
      total_comm := fun _ _ => by
        funext j
        exact @Subsingleton.elim S _ _ _
      relation_mem := fun r => nomatch r
      partial_mem := fun p => nomatch p
      partial_comm := fun p => nomatch p
      quantity_comm := fun _ _ => by
        funext j
        exact @Subsingleton.elim S _ _ _ }
  exact preserves_identity_of_modelHom _ f (fun _ _ => rfl)

end SHIGURE.PolynomialRealizations.LinearChangeExamples
