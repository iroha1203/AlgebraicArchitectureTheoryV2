import Formal.SHIGURE.Part3.QuotientsSymmetry.Congruences
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Discrete.Basic

/-! # Quotient repairs and their interval classification

Definitions 9.4 and Theorem 9.5 retain all factor arrows, including noninvertible
ones. Taking the core is a separate operation used for the Chapter 8 comparison.

## Implementation notes

Quotients are actual mathlib quotients. The classification functor takes the
kernel of the actual surjection, rather than recording a chosen kernel as input.
Raw two-stage operation quotients use a singleton observation sort, so the
two-stage congruence theorem does not require observation preservation.
-/

universe u

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

variable {E O : Type u} (A : UnarySystem E O)

/-- Definition 9.4: a surjective semantic arrow satisfying the given identifications. -/
structure QuotientRepair (R : A.State → A.State → Prop) where
  /-- The concrete quotient model. -/
  target : UnarySystem E O
  /-- The actual semantic quotient map. -/
  q : A ⟶ target
  /-- The map reaches every quotient state, also when the source is empty. -/
  surjective : Function.Surjective q.toFun
  /-- The primitive identification requirements. -/
  identifies : ∀ x y, R x y → q.toFun x = q.toFun y

/-- Equation (9.3), with its ordinary inclusion-order category. -/
abbrev RepairInterval (R : A.State → A.State → Prop) :=
  Set.Icc (generated A R) (observationCongruence A)

namespace QuotientRepair

variable {A} {R : A.State → A.State → Prop}

/-- With no required identifications, the original system is a concrete quotient repair. -/
def identity (A : UnarySystem E O) : QuotientRepair A (fun _ _ => False) where
  target := A
  q := 𝟙 A
  surjective := Function.surjective_id
  identifies _ _ h := False.elim h

/-- Definition 9.4: every semantic factor map is a comparison, without invertibility. -/
@[ext]
structure Hom (Q Q' : QuotientRepair A R) where
  /-- The actual factor map of quotient states. -/
  map : Q.target ⟶ Q'.target
  /-- It lies over the original state set. -/
  over (x : A.State) : map.toFun (Q.q.toFun x) = Q'.q.toFun x

/-- Actual quotient models and all source-preserving factor maps form the repair category. -/
instance category : Category (QuotientRepair A R) where
  Hom := Hom
  id Q := ⟨𝟙 Q.target, fun _ => rfl⟩
  comp f g := ⟨f.map ≫ g.map, fun x => by
    change g.map.toFun (f.map.toFun (_)) = _
    rw [f.over, g.over]⟩
  id_comp := by intros; apply Hom.ext; rfl
  comp_id := by intros; apply Hom.ext; rfl
  assoc := by intros; apply Hom.ext; rfl

/-- Theorem 9.5's forward object map: the kernel is calculated from `q`. -/
def kernel (Q : QuotientRepair A R) : OperationCongruence A where
  toSetoid := Setoid.ker Q.q.toFun
  stable := by
    intro e x y h
    change Q.q.toFun (A.operation e _) = Q.q.toFun (A.operation e _)
    rw [Q.q.operation_comm, Q.q.operation_comm, h]

/-- Kernel relatedness is precisely equality after the actual quotient map. -/
theorem kernel_iff (Q : QuotientRepair A R) (x y : A.State) :
    Q.kernel x y ↔ Q.q.toFun x = Q.q.toFun y := Iff.rfl

/-- A quotient repair's kernel lies in the stated interval, with no extra premise. -/
theorem kernel_mem_interval (Q : QuotientRepair A R) :
    generated A R ≤ Q.kernel ∧ Q.kernel ≤ observationCongruence A := by
  constructor
  · exact (generated_le_iff A R Q.kernel).2 Q.identifies
  · apply (le_observationCongruence_iff A Q.kernel).2
    intro x y h
    exact (Q.q.observe_comm x).symm.trans
      ((congrArg Q.target.observe h).trans (Q.q.observe_comm y))

/-- Theorem 9.5's first-isomorphism correspondence is mathlib's quotient-by-kernel equivalence. -/
noncomputable def kernelEquiv (Q : QuotientRepair A R) :
    Quotient Q.kernel.toSetoid ≃ Q.target.State :=
  Setoid.quotientKerEquivOfSurjective Q.q.toFun Q.surjective

/-- The kernel equivalence sends a state class to its original quotient image. -/
theorem kernelEquiv_mk (Q : QuotientRepair A R) (x : A.State) :
    Q.kernelEquiv (Quotient.mk Q.kernel.toSetoid x) = Q.q.toFun x := by
  rfl

/-- Every factor map yields inclusion of the calculated kernels. -/
theorem kernel_mono {Q Q' : QuotientRepair A R} (f : Q ⟶ Q') : Q.kernel ≤ Q'.kernel := by
  intro x y h
  change Q'.q.toFun x = Q'.q.toFun y
  rw [← f.over x, ← f.over y, h]

/-- Theorem 9.5's kernel functor to the actual order category. -/
def kernelFunctor : QuotientRepair A R ⥤ RepairInterval A R where
  obj Q := ⟨Q.kernel, Q.kernel_mem_interval⟩
  map f := homOfLE (kernel_mono f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A candidate state function from chosen preimages; kernel inclusion supplies its factor law below. -/
noncomputable def factorFunction (Q Q' : QuotientRepair A R) :
    Q.target.State → Q'.target.State :=
  fun z => Q'.q.toFun (Function.surjInv Q.surjective z)

/-- The factor function is independent of the chosen preimage. -/
theorem factorFunction_over (Q Q' : QuotientRepair A R) (h : Q.kernel ≤ Q'.kernel)
    (x : A.State) : Q.factorFunction Q' (Q.q.toFun x) = Q'.q.toFun x := by
  apply h
  exact Function.surjInv_eq Q.surjective (Q.q.toFun x)

/-- Kernel inclusion makes the factor function operation preserving. -/
theorem factorFunction_operation (Q Q' : QuotientRepair A R) (h : Q.kernel ≤ Q'.kernel)
    (e : E) (z : Q.target.State) :
    Q.factorFunction Q' (Q.target.operation e z) =
      Q'.target.operation e (Q.factorFunction Q' z) := by
  obtain ⟨x, rfl⟩ := Q.surjective z
  rw [← Q.q.operation_comm, Q.factorFunction_over Q' h, Q.factorFunction_over Q' h,
    Q'.q.operation_comm]

/-- For Theorem 9.5, surjectivity supplies a representative and kernel inclusion lets both quotient
observations reduce to its value. -/
theorem factorFunction_observe (Q Q' : QuotientRepair A R) (h : Q.kernel ≤ Q'.kernel)
    (z : Q.target.State) :
    Q'.target.observe (Q.factorFunction Q' z) = Q.target.observe z := by
  obtain ⟨x, rfl⟩ := Q.surjective z
  rw [Q.factorFunction_over Q' h, Q'.q.observe_comm, Q.q.observe_comm]

/-- Theorem 9.5's inverse on arrows: construct the unique semantic factor. -/
noncomputable def factor (Q Q' : QuotientRepair A R) (h : Q.kernel ≤ Q'.kernel) : Q ⟶ Q' where
  map :=
    { toFun := Q.factorFunction Q'
      operation_comm := Q.factorFunction_operation Q' h
      observe_comm := Q.factorFunction_observe Q' h }
  over := Q.factorFunction_over Q' h

/-- All comparison maps are uniquely determined by their values over the original states. -/
theorem hom_subsingleton (Q Q' : QuotientRepair A R) : Subsingleton (Q ⟶ Q') := by
  constructor
  intro f g
  apply Hom.ext
  apply UnarySystem.Hom.ext
  funext z
  obtain ⟨x, rfl⟩ := Q.surjective z
  exact (f.over x).trans (g.over x).symm

/-- Theorem 9.5 classifies the entire hom set, not just isomorphisms. -/
theorem nonempty_hom_iff (Q Q' : QuotientRepair A R) :
    Nonempty (Q ⟶ Q') ↔ Q.kernel ≤ Q'.kernel := by
  exact ⟨fun ⟨f⟩ => kernel_mono f, fun h => ⟨Q.factor Q' h⟩⟩

/-- The comparison equation in Definition 9.4 turns each preimage under the second quotient into a
preimage under the factor. -/
theorem factor_surjective {Q Q' : QuotientRepair A R} (f : Q ⟶ Q') :
    Function.Surjective f.map.toFun := by
  intro z
  obtain ⟨x, rfl⟩ := Q'.surjective z
  exact ⟨Q.q.toFun x, f.over x⟩

/-- Isomorphism over the original source is exactly equality of kernels. -/
theorem iso_iff_kernel_eq (Q Q' : QuotientRepair A R) :
    Nonempty (Q ≅ Q') ↔ Q.kernel = Q'.kernel := by
  constructor
  · rintro ⟨f⟩
    exact le_antisymm (kernel_mono f.hom) (kernel_mono f.inv)
  · intro h
    letI := hom_subsingleton Q Q
    letI := hom_subsingleton Q' Q'
    exact ⟨⟨Q.factor Q' h.le, Q'.factor Q h.ge,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end QuotientRepair

namespace OperationCongruence

variable {A}

/-- Observations descend exactly because of the upper interval inequality. -/
theorem observe_eq_of_related (θ : OperationCongruence A) (hθ : θ ≤ observationCongruence A)
    {x y : A.State} (h : θ x y) : A.observe x = A.observe y := by
  exact (hθ h) []

/-- Theorem 9.5's concrete quotient model, with descended operations and readout. -/
def quotientSystem (θ : OperationCongruence A) (hθ : θ ≤ observationCongruence A) :
    UnarySystem E O where
  State := Quotient θ.toSetoid
  operation e := Quotient.map' (A.operation e) (fun _ _ h => θ.stable e h)
  observe := Quotient.lift A.observe (fun _ _ h => θ.observe_eq_of_related hθ h)

/-- The concrete quotient projection is a semantic arrow. -/
def quotientMap (θ : OperationCongruence A) (hθ : θ ≤ observationCongruence A) :
    A ⟶ θ.quotientSystem hθ where
  toFun := Quotient.mk θ.toSetoid
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- The actual quotient projection is onto, including the empty-state case. -/
theorem quotientMap_surjective (θ : OperationCongruence A) (hθ : θ ≤ observationCongruence A) :
    Function.Surjective (θ.quotientMap hθ).toFun := by
  exact Quotient.mk_surjective

/-- Relatedness can be read as equality of concrete quotient classes. -/
theorem quotientMap_eq_iff (θ : OperationCongruence A) (hθ : θ ≤ observationCongruence A)
    (x y : A.State) :
    (θ.quotientMap hθ).toFun x = (θ.quotientMap hθ).toFun y ↔ θ x y := by
  exact Quotient.eq

end OperationCongruence

/-- Theorem 9.5's canonical inverse construction from an interval element. -/
def canonicalRepair (R : A.State → A.State → Prop) (θ : RepairInterval A R) :
    QuotientRepair A R where
  target := θ.val.quotientSystem θ.property.2
  q := θ.val.quotientMap θ.property.2
  surjective := θ.val.quotientMap_surjective θ.property.2
  identifies x y h := Quotient.sound (θ.property.1 (requirement_le_generated A R x y h))

/-- Taking the kernel of the canonical quotient returns the original congruence. -/
theorem canonicalRepair_kernel (R : A.State → A.State → Prop) (θ : RepairInterval A R) :
    (canonicalRepair A R θ).kernel = θ.val := by
  apply OperationCongruence.ext_rel
  intro x y
  exact Quotient.eq

/-- The kernel functor is fully faithful and essentially surjective. -/
theorem kernelFunctor_isEquivalence (R : A.State → A.State → Prop) :
    (QuotientRepair.kernelFunctor (A := A) (R := R)).IsEquivalence := by
  classical
  refine { faithful := ?_, full := ?_, essSurj := ?_ }
  · constructor
    intro Q Q' f g _
    exact (QuotientRepair.hom_subsingleton Q Q').elim f g
  · constructor
    intro Q Q' f
    refine ⟨Q.factor Q' (leOfHom f), ?_⟩
    exact Subsingleton.elim _ _
  · apply Functor.essSurj_of_surj
    intro θ
    refine ⟨canonicalRepair A R θ, ?_⟩
    apply Subtype.ext
    exact canonicalRepair_kernel A R θ

/-- Theorem 9.5: classification as an equivalence of categories, including noninvertible factors. -/
noncomputable def quotientRepairEquivalence (R : A.State → A.State → Prop) :
    QuotientRepair A R ≌ RepairInterval A R := by
  letI := kernelFunctor_isEquivalence A R
  exact (QuotientRepair.kernelFunctor (A := A) (R := R)).asEquivalence

/-- The abstract inverse agrees, up to the required source-preserving isomorphism, with the concrete quotient. -/
theorem quotientRepairEquivalence_inverse_iso (R : A.State → A.State → Prop)
    (θ : RepairInterval A R) :
    Nonempty ((quotientRepairEquivalence A R).inverse.obj θ ≅ canonicalRepair A R θ) := by
  classical
  apply (QuotientRepair.iso_iff_kernel_eq _ _).2
  have h := (quotientRepairEquivalence A R).counitIso.app θ
  have hk : ((quotientRepairEquivalence A R).inverse.obj θ).kernel = θ.val :=
    le_antisymm (leOfHom h.hom) (leOfHom h.inv)
  exact hk.trans (canonicalRepair_kernel A R θ).symm

/-- Theorem 9.5's necessary and sufficient existence condition. -/
theorem quotientRepair_nonempty_iff (R : A.State → A.State → Prop) :
    Nonempty (QuotientRepair A R) ↔ generated A R ≤ observationCongruence A := by
  constructor
  · rintro ⟨Q⟩
    exact Q.kernel_mem_interval.1.trans Q.kernel_mem_interval.2
  · intro h
    exact ⟨canonicalRepair A R ⟨generated A R, le_rfl, h⟩⟩

/-- Surjective descent determines the operations and observation uniquely. -/
theorem descent_unique (Q : Type u) (q : A.State → Q) (hq : Function.Surjective q)
    (T T' : E → Q → Q) (o o' : Q → O)
    (hT : ∀ e x, q (A.operation e x) = T e (q x))
    (hT' : ∀ e x, q (A.operation e x) = T' e (q x))
    (ho : ∀ x, o (q x) = A.observe x) (ho' : ∀ x, o' (q x) = A.observe x) :
    T = T' ∧ o = o' := by
  constructor
  · funext e z
    obtain ⟨x, rfl⟩ := hq z
    exact (hT e x).symm.trans (hT' e x)
  · funext z
    obtain ⟨x, rfl⟩ := hq z
    exact (ho x).trans (ho' x).symm

/-- Theorem 9.5 is valid on empty state sets; all quotient targets are then empty. -/
theorem empty_state_target (R : A.State → A.State → Prop) [IsEmpty A.State]
    (Q : QuotientRepair A R) : IsEmpty Q.target.State := by
  exact ⟨fun z => by
    obtain ⟨x, _⟩ := Q.surjective z
    exact isEmptyElim x⟩

/-- On the empty source the interval is inhabited and all congruences coincide. -/
theorem empty_state_classification (R : A.State → A.State → Prop) [IsEmpty A.State] :
    Nonempty (QuotientRepair A R) ∧ Subsingleton (RepairInterval A R) := by
  constructor
  · apply (quotientRepair_nonempty_iff A R).2
    intro x
    exact isEmptyElim x
  · constructor
    intro θ φ
    apply Subtype.ext
    apply OperationCongruence.ext_rel
    intro x
    exact isEmptyElim x

/-- Equation Laws for arbitrary operation words descend to every quotient repair. -/
theorem quotient_word_law (R : A.State → A.State → Prop) (Q : QuotientRepair A R)
    (v w : List E) (h : ∀ x, A.word v x = A.word w x) :
    ∀ z, Q.target.word v z = Q.target.word w z := by
  intro z
  obtain ⟨x, rfl⟩ := Q.surjective z
  rw [← Q.q.word_comm, ← Q.q.word_comm, h x]

/-- Raw operation quotient: observations are forgotten when the congruence need not preserve them. -/
def operationQuotient (θ : OperationCongruence A) : UnarySystem E PUnit where
  State := Quotient θ.toSetoid
  operation e := Quotient.map' (A.operation e) (fun _ _ h => θ.stable e h)
  observe _ := PUnit.unit

/-- Push an additional relation on original states onto the first quotient. -/
def quotientRequirement (θ : OperationCongruence A) (R' : A.State → A.State → Prop)
    (x y : (operationQuotient A θ).State) : Prop :=
  ∃ a b, R' a b ∧ x = Quotient.mk θ.toSetoid a ∧ y = Quotient.mk θ.toSetoid b

/-- Pull a congruence on a concrete quotient back to the original states. -/
def pullbackQuotientCongruence (θ : OperationCongruence A)
    (φ : OperationCongruence (operationQuotient A θ)) : OperationCongruence A where
  toSetoid := Setoid.comap (Quotient.mk θ.toSetoid) φ.toSetoid
  stable := by
    intro e x y h
    exact φ.stable e h

/-- Chapter 9.2: the least two-stage kernel is the join with the additional generated requirements. -/
theorem two_stage_kernel (θ : OperationCongruence A) (R' : A.State → A.State → Prop) :
    pullbackQuotientCongruence A θ
      (generated (operationQuotient A θ) (quotientRequirement A θ R')) =
      θ ⊔ generated A R' := by
  let J := θ ⊔ generated A R'
  let π : (operationQuotient A θ).State → (operationQuotient A J).State :=
    Quotient.map' id (fun _ _ h => (show θ ≤ J from le_sup_left) h)
  have hop (e : E) (z : (operationQuotient A θ).State) :
      π ((operationQuotient A θ).operation e z) =
        (operationQuotient A J).operation e (π z) := by
    induction z using Quotient.inductionOn with
    | h x => rfl
  let δ : OperationCongruence (operationQuotient A θ) :=
    { toSetoid := Setoid.ker π
      stable := fun e x y h => by
        change π ((operationQuotient A θ).operation e x) =
          π ((operationQuotient A θ).operation e y)
        rw [hop, hop, h] }
  have hg : generated (operationQuotient A θ) (quotientRequirement A θ R') ≤ δ := by
    apply (generated_le_iff _ _ _).2
    rintro x y ⟨a, b, hab, rfl, rfl⟩
    exact Quotient.sound ((show generated A R' ≤ J from le_sup_right)
      (requirement_le_generated A R' a b hab))
  apply le_antisymm
  · intro x y h
    exact Quotient.exact (hg h)
  · apply sup_le
    · intro x y h
      change generated (operationQuotient A θ) (quotientRequirement A θ R')
        (Quotient.mk θ.toSetoid x) (Quotient.mk θ.toSetoid y)
      rw [Quotient.sound h]
    · apply (generated_le_iff A _ _).2
      intro x y h
      exact requirement_le_generated _ _ _ _ ⟨x, y, h, rfl, rfl⟩

/-- The second-stage quotient and one-stage join quotient are isomorphic over the original source. -/
theorem two_stage_quotient_iso (θ : OperationCongruence A) (R' : A.State → A.State → Prop) :
    ∃ f : operationQuotient (operationQuotient A θ)
        (generated (operationQuotient A θ) (quotientRequirement A θ R')) ≅
        operationQuotient A (θ ⊔ generated A R'),
      ∀ x : A.State,
        f.hom.toFun (Quotient.mk _ (Quotient.mk θ.toSetoid x)) = Quotient.mk _ x := by
  let γ := generated (operationQuotient A θ) (quotientRequirement A θ R')
  let J := θ ⊔ generated A R'
  let π : (operationQuotient A θ).State → (operationQuotient A J).State :=
    Quotient.map' id (fun _ _ h => (show θ ≤ J from le_sup_left) h)
  have hπ (x y : (operationQuotient A θ).State) (h : γ x y) : π x = π y := by
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        change pullbackQuotientCongruence A θ γ a b at h
        rw [two_stage_kernel] at h
        exact h
  let f : operationQuotient (operationQuotient A θ) γ ⟶ operationQuotient A J :=
    { toFun := Quotient.lift π hπ
      operation_comm := fun e z => by
        induction z using Quotient.inductionOn with
        | h x =>
          induction x using Quotient.inductionOn with
          | h a => rfl
      observe_comm := fun _ => rfl }
  have hf : Function.Bijective f.toFun := by
    constructor
    · intro x y h
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b =>
          apply Quotient.sound
          induction a using Quotient.inductionOn with
          | h a =>
            induction b using Quotient.inductionOn with
            | h b =>
              have hab : J a b := Quotient.exact h
              change pullbackQuotientCongruence A θ γ a b
              rw [two_stage_kernel]
              exact hab
    · intro z
      induction z using Quotient.inductionOn with
      | h x => exact ⟨Quotient.mk _ (Quotient.mk θ.toSetoid x), rfl⟩
  exact ⟨UnarySystem.isoOfBijective f hf, fun _ => rfl⟩

/-- The two-stage operation quotient preserves observations exactly when both requirements do. -/
theorem two_stage_observation_iff (θ : OperationCongruence A) (R' : A.State → A.State → Prop) :
    θ ⊔ generated A R' ≤ observationCongruence A ↔
      θ ≤ observationCongruence A ∧ generated A R' ≤ observationCongruence A := by
  exact sup_le_iff

/-- Chapter 9.2's comparison target is discrete once only invertible factor maps remain. -/
theorem repair_core_discrete_isEquivalence (R : A.State → A.State → Prop) :
    Nonempty (CategoryTheory.Core (QuotientRepair A R) ≌ Discrete (RepairInterval A R)) := by
  classical
  let F : CategoryTheory.Core (QuotientRepair A R) ⥤ Discrete (RepairInterval A R) :=
    { obj := fun Q => Discrete.mk ⟨Q.of.kernel, Q.of.kernel_mem_interval⟩
      map := fun f => Discrete.eqToHom (by
        apply Subtype.ext
        exact (QuotientRepair.iso_iff_kernel_eq _ _).1 ⟨f.iso⟩) }
  have hF : F.IsEquivalence := by
    refine { faithful := ?_, full := ?_, essSurj := ?_ }
    · constructor
      intro Q Q' f g _
      apply Core.hom_ext
      exact (QuotientRepair.hom_subsingleton Q.of Q'.of).elim _ _
    · constructor
      intro Q Q' f
      have hk : Q.of.kernel = Q'.of.kernel :=
        congrArg Subtype.val (Discrete.eq_of_hom f)
      obtain ⟨i⟩ := (QuotientRepair.iso_iff_kernel_eq _ _).2 hk
      exact ⟨⟨i⟩, Subsingleton.elim _ _⟩
    · apply Functor.essSurj_of_surj
      intro θ
      refine ⟨⟨canonicalRepair A R θ.as⟩, ?_⟩
      apply Discrete.ext
      apply Subtype.ext
      exact canonicalRepair_kernel A R θ.as
  letI := hF
  exact ⟨F.asEquivalence⟩



end SHIGURE.QuotientsSymmetry
