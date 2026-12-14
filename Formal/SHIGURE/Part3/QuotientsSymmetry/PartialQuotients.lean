import Formal.SHIGURE.Part3.QuotientsSymmetry.PartialTotalization

/-! # Exact-domain partial quotient classification

Theorem 9.20 uses the separated totalization interval and actual partial domains.

## Implementation notes

The forward functor computes the kernel of the actual extended surjection. The
inverse restricts an interval congruence to ordinary states and descends each
partial operation through the resulting quotient. The isomorphism with an
arbitrary repair acts on representatives by its projection.
-/

universe u

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

variable {E O : Type u} (A : PartialUnarySystem E O)

/-- Theorem 9.20: an actual surjective exact-domain map satisfying the input requirements. -/
structure PartialQuotientRepair (R : A.State → A.State → Prop) where
  /-- The concrete partial quotient system. -/
  target : PartialUnarySystem E O
  /-- Its exact-domain projection. -/
  q : A ⟶ target
  /-- Surjectivity is required also for an empty source. -/
  surjective : Function.Surjective q.toFun
  /-- Only the original identification requirements are input. -/
  identifies : ∀ x y, R x y → q.toFun x = q.toFun y

namespace PartialQuotientRepair

variable {A} {R : A.State → A.State → Prop}

/-- Theorem 9.20 retains all exact-domain factor arrows. -/
@[ext]
structure Hom (Q Q' : PartialQuotientRepair A R) where
  /-- The semantic factor. -/
  map : Q.target ⟶ Q'.target
  /-- The comparison lies over the original states. -/
  over (x : A.State) : map.toFun (Q.q.toFun x) = Q'.q.toFun x

/-- Partial quotient repairs form the source-preserving factor category. -/
instance : Category (PartialQuotientRepair A R) where
  Hom := Hom
  id Q := ⟨𝟙 Q.target, fun _ => rfl⟩
  comp f g := ⟨f.map ≫ g.map, fun x => by
    change g.map.toFun (f.map.toFun _) = _
    rw [f.over, g.over]⟩
  id_comp := by intros; apply Hom.ext; rfl
  comp_id := by intros; apply Hom.ext; rfl
  assoc := by intros; apply Hom.ext; rfl

/-- Totalization preserves surjectivity of the actual projection. -/
theorem totalize_surjective (Q : PartialQuotientRepair A R) :
    Function.Surjective Q.q.totalize.toFun := by
  rintro (_ | y)
  · exact ⟨none, rfl⟩
  · obtain ⟨x, rfl⟩ := Q.surjective y
    exact ⟨some x, rfl⟩

/-- A partial quotient becomes a total quotient of the separated totalization. -/
noncomputable def toTotalRepair (Q : PartialQuotientRepair A R) :
    QuotientRepair A.totalize (A.liftRequirement R) where
  target := Q.target.totalize
  q := Q.q.totalize
  surjective := Q.totalize_surjective
  identifies := by
    rintro x y ⟨a, b, rfl, rfl, h⟩
    exact congrArg some (Q.identifies a b h)

/-- The interval kernel is computed from the extended projection. -/
noncomputable def kernel (Q : PartialQuotientRepair A R) : OperationCongruence A.totalize :=
  Q.toTotalRepair.kernel

/-- Original-state kernel pairs are exactly equal projection values. -/
theorem kernel_some_iff (Q : PartialQuotientRepair A R) (x y : A.State) :
    Q.kernel (some x) (some y) ↔ Q.q.toFun x = Q.q.toFun y := by
  change some (Q.q.toFun x) = some (Q.q.toFun y) ↔ _
  exact Option.some_inj

/-- Theorem 9.20's calculated kernel belongs to the claimed interval. -/
theorem kernel_mem_interval (Q : PartialQuotientRepair A R) :
    generated A.totalize (A.liftRequirement R) ≤ Q.kernel ∧
      Q.kernel ≤ observationCongruence A.totalize := Q.toTotalRepair.kernel_mem_interval

/-- Every factor arrow induces inclusion of the calculated kernels. -/
theorem kernel_mono {Q Q' : PartialQuotientRepair A R} (f : Q ⟶ Q') :
    Q.kernel ≤ Q'.kernel := by
  let g : Q.toTotalRepair ⟶ Q'.toTotalRepair :=
    ⟨f.map.totalize, fun x => by
      cases x with
      | none => rfl
      | some x => exact congrArg some (f.over x)⟩
  exact QuotientRepair.kernel_mono g

/-- Theorem 9.20 sends each partial repair to its totalized kernel and uses the factor equation to
obtain inclusion on arrows. -/
noncomputable def kernelFunctor : PartialQuotientRepair A R ⥤ A.PartialRepairInterval R where
  obj Q := ⟨Q.kernel, Q.kernel_mem_interval⟩
  map f := homOfLE (kernel_mono f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Apply the second projection to a chosen preimage under the first. Kernel inclusion gives
independence of the representative in `factorFunction_over`. -/
noncomputable def factorFunction (Q Q' : PartialQuotientRepair A R) :
    Q.target.State → Q'.target.State :=
  fun z => Q'.q.toFun (Function.surjInv Q.surjective z)

/-- Factor values over the source are independent of the chosen preimage. -/
theorem factorFunction_over (Q Q' : PartialQuotientRepair A R) (h : Q.kernel ≤ Q'.kernel)
    (x : A.State) : Q.factorFunction Q' (Q.q.toFun x) = Q'.q.toFun x := by
  apply (Q'.kernel_some_iff _ _).mp
  apply h
  exact (Q.kernel_some_iff _ _).mpr (Function.surjInv_eq Q.surjective (Q.q.toFun x))

/-- Theorem 9.20: kernel inclusion forces exact preservation of the quotient domains. -/
theorem factorFunction_domain (Q Q' : PartialQuotientRepair A R) (h : Q.kernel ≤ Q'.kernel)
    (e : E) (z : Q.target.State) :
    (Q.target.operation e z).Dom ↔
      (Q'.target.operation e (Q.factorFunction Q' z)).Dom := by
  obtain ⟨x, rfl⟩ := Q.surjective z
  rw [Q.factorFunction_over Q' h x]
  exact (Q.q.domain_iff e x).symm.trans (Q'.q.domain_iff e x)

/-- The induced factor preserves every defined operation value. -/
theorem factorFunction_operation (Q Q' : PartialQuotientRepair A R)
    (h : Q.kernel ≤ Q'.kernel) (e : E) (z : Q.target.State)
    (hz : (Q.target.operation e z).Dom) :
    Q.factorFunction Q' ((Q.target.operation e z).get hz) =
      (Q'.target.operation e (Q.factorFunction Q' z)).get
        ((Q.factorFunction_domain Q' h e z).mp hz) := by
  obtain ⟨x, rfl⟩ := Q.surjective z
  have hx := (Q.q.domain_iff e x).mpr hz
  calc
    _ = Q.factorFunction Q' (Q.q.toFun ((A.operation e x).get hx)) :=
      congrArg _ (Q.q.operation_comm e x hx).symm
    _ = Q'.q.toFun ((A.operation e x).get hx) := Q.factorFunction_over Q' h _
    _ = (Q'.target.operation e (Q'.q.toFun x)).get _ := Q'.q.operation_comm e x hx
    _ = _ := Part.get_eq_get_of_eq _ _ (congrArg (Q'.target.operation e)
      (Q.factorFunction_over Q' h x).symm)

/-- The induced factor preserves the fixed observation. -/
theorem factorFunction_observe (Q Q' : PartialQuotientRepair A R)
    (h : Q.kernel ≤ Q'.kernel) (z : Q.target.State) :
    Q'.target.observe (Q.factorFunction Q' z) = Q.target.observe z := by
  obtain ⟨x, rfl⟩ := Q.surjective z
  rw [Q.factorFunction_over Q' h x, Q'.q.observe_comm, Q.q.observe_comm]

/-- Construct the entire factor arrow from kernel inclusion. -/
noncomputable def factor (Q Q' : PartialQuotientRepair A R)
    (h : Q.kernel ≤ Q'.kernel) : Q ⟶ Q' where
  map :=
    { toFun := Q.factorFunction Q'
      domain_iff := Q.factorFunction_domain Q' h
      operation_comm := Q.factorFunction_operation Q' h
      observe_comm := Q.factorFunction_observe Q' h }
  over := Q.factorFunction_over Q' h

/-- Theorem 9.20: a factor exists precisely for kernel inclusion. -/
theorem nonempty_hom_iff (Q Q' : PartialQuotientRepair A R) :
    Nonempty (Q ⟶ Q') ↔ Q.kernel ≤ Q'.kernel := by
  exact ⟨fun ⟨f⟩ => kernel_mono f, fun h => ⟨Q.factor Q' h⟩⟩

/-- Theorem 9.20: surjectivity makes every factor unique. -/
theorem hom_subsingleton (Q Q' : PartialQuotientRepair A R) : Subsingleton (Q ⟶ Q') := by
  constructor
  intro f g
  apply Hom.ext
  apply PartialUnarySystem.Hom.ext
  funext z
  obtain ⟨x, rfl⟩ := Q.surjective z
  exact (f.over x).trans (g.over x).symm

end PartialQuotientRepair

namespace PartialUnarySystem

variable {A}

/-- Restriction of the totalized congruence is an actual setoid on original states. -/
def restrictedSetoid {R : A.State → A.State → Prop} (θ : A.PartialRepairInterval R) :
    Setoid A.State := Setoid.comap some θ.val.toSetoid

/-- The upper interval inequality isolates bottom in its own singleton class. -/
theorem bottom_class_singleton {R : A.State → A.State → Prop}
    (θ : A.PartialRepairInterval R) (x : Option A.State) :
    θ.val x none ↔ x = none := by
  constructor
  · intro h
    cases x with
    | none => rfl
    | some x => exact (A.totalObserve_some_ne_none x
        (θ.val.observe_eq_of_related θ.property.2 h)).elim
  · rintro rfl
    exact θ.val.toSetoid.refl' _

/-- Related original states have exactly the same primitive operation domain. -/
theorem domain_saturated {R : A.State → A.State → Prop} (θ : A.PartialRepairInterval R)
    (e : E) {x y : A.State} (hxy : θ.val (some x) (some y)) :
    (A.operation e x).Dom ↔ (A.operation e y).Dom := by
  classical
  have hs := θ.val.stable e hxy
  change θ.val (A.operation e x).toOption (A.operation e y).toOption at hs
  have forward {p q : Part A.State} (hpq : θ.val p.toOption q.toOption)
      (hp : p.Dom) : q.Dom := by
    by_contra hn
    rw [Part.Dom.toOption hp, Part.toOption_eq_none_iff.mpr hn] at hpq
    cases (bottom_class_singleton θ _).mp hpq
  exact ⟨forward hs, forward (θ.val.toSetoid.symm' hs)⟩

/-- Defined operation values respect the restricted congruence. -/
theorem operation_related {R : A.State → A.State → Prop} (θ : A.PartialRepairInterval R)
    (e : E) {x y : A.State} (hxy : θ.val (some x) (some y))
    (hx : (A.operation e x).Dom) (hy : (A.operation e y).Dom) :
    θ.val (some ((A.operation e x).get hx)) (some ((A.operation e y).get hy)) := by
  classical
  have hs := θ.val.stable e hxy
  change θ.val (A.operation e x).toOption (A.operation e y).toOption at hs
  rwa [Part.Dom.toOption hx, Part.Dom.toOption hy] at hs

/-- Observation descent uses the empty word of the interval upper inequality. -/
theorem observe_related {R : A.State → A.State → Prop} (θ : A.PartialRepairInterval R)
    {x y : A.State} (hxy : θ.val (some x) (some y)) : A.observe x = A.observe y := by
  exact Option.some.inj (θ.val.observe_eq_of_related θ.property.2 hxy)

/-- Partial operation descent retains both domain and defined values. -/
theorem quotient_operation_wellDefined {R : A.State → A.State → Prop}
    (θ : A.PartialRepairInterval R) (e : E) {x y : A.State}
    (hxy : (restrictedSetoid θ) x y) :
    Part.map (Quotient.mk (restrictedSetoid θ)) (A.operation e x) =
      Part.map (Quotient.mk (restrictedSetoid θ)) (A.operation e y) := by
  refine Part.ext' ?_ ?_
  · exact domain_saturated θ e hxy
  · intro hx hy
    exact Quotient.sound (operation_related θ e hxy hx hy)

/-- Theorem 9.20's concrete `S/θ`, with genuinely descended partial operations. -/
noncomputable def quotientSystem {R : A.State → A.State → Prop}
    (θ : A.PartialRepairInterval R) : PartialUnarySystem E O where
  State := Quotient (restrictedSetoid θ)
  operation e := Quotient.lift
    (fun x => Part.map (Quotient.mk (restrictedSetoid θ)) (A.operation e x))
    (fun _ _ h => quotient_operation_wellDefined θ e h)
  observe := Quotient.lift A.observe (fun _ _ h => observe_related θ h)

/-- The quotient operation's domain is precisely the image `q(D_e)`. -/
theorem quotient_domain_iff_image {R : A.State → A.State → Prop}
    (θ : A.PartialRepairInterval R) (e : E) (z : (PartialUnarySystem.quotientSystem θ).State) :
    ((PartialUnarySystem.quotientSystem θ).operation e z).Dom ↔
      ∃ x : A.State, (A.operation e x).Dom ∧ Quotient.mk (restrictedSetoid θ) x = z := by
  constructor
  · induction z using Quotient.inductionOn with
    | h x => exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

/-- On a representative the quotient operation has exactly the original domain. -/
theorem quotient_domain_mk_iff {R : A.State → A.State → Prop}
    (θ : A.PartialRepairInterval R) (e : E) (x : A.State) :
    (A.operation e x).Dom ↔
      ((PartialUnarySystem.quotientSystem θ).operation e (Quotient.mk (restrictedSetoid θ) x)).Dom := Iff.rfl

/-- Theorem 9.20's concrete projection preserves and reflects operation domains. -/
noncomputable def quotientMap {R : A.State → A.State → Prop}
    (θ : A.PartialRepairInterval R) : A ⟶ (PartialUnarySystem.quotientSystem θ) where
  toFun := Quotient.mk (restrictedSetoid θ)
  domain_iff := quotient_domain_mk_iff θ
  operation_comm _ _ _ := rfl
  observe_comm _ := rfl

/-- The canonical concrete quotient realizes every element of the totalized interval. -/
noncomputable def canonicalPartialRepair (R : A.State → A.State → Prop)
    (θ : A.PartialRepairInterval R) : PartialQuotientRepair A R where
  target := (PartialUnarySystem.quotientSystem θ)
  q := PartialUnarySystem.quotientMap θ
  surjective := Quotient.mk_surjective
  identifies x y h := Quotient.sound
    (θ.property.1 (requirement_le_generated A.totalize (A.liftRequirement R)
      (some x) (some y) ⟨x, y, rfl, rfl, h⟩))

/-- The calculated totalized kernel recovers the entire original interval congruence. -/
theorem canonicalPartialRepair_kernel (R : A.State → A.State → Prop)
    (θ : A.PartialRepairInterval R) : (canonicalPartialRepair R θ).kernel = θ.val := by
  apply OperationCongruence.ext_rel
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact ⟨fun _ => θ.val.toSetoid.refl' _, fun _ => rfl⟩
    | some y =>
      constructor
      · intro h
        cases h
      · intro h
        cases (bottom_class_singleton θ _).mp (θ.val.toSetoid.symm' h)
  | some x =>
    cases y with
    | none =>
      constructor
      · intro h
        cases h
      · intro h
        cases (bottom_class_singleton θ _).mp h
    | some y =>
      exact ((canonicalPartialRepair R θ).kernel_some_iff x y).trans Quotient.eq

/-- On a representative, the descended partial operation returns the class of its value. -/
theorem quotient_operation_mk_get {R : A.State → A.State → Prop}
    (θ : A.PartialRepairInterval R) (e : E) (x : A.State) (hx : (A.operation e x).Dom) :
    ((quotientSystem θ).operation e (Quotient.mk (restrictedSetoid θ) x)).get
      ((quotient_domain_mk_iff θ e x).mp hx) =
      Quotient.mk (restrictedSetoid θ) ((A.operation e x).get hx) := rfl

/-- The observation at a quotient class is its representative's observation. -/
theorem quotient_observe_mk {R : A.State → A.State → Prop}
    (θ : A.PartialRepairInterval R) (x : A.State) :
    (quotientSystem θ).observe (Quotient.mk (restrictedSetoid θ) x) = A.observe x := rfl

/-- Theorem 9.20 sends an interval inclusion to the unique factor between concrete quotients. -/
noncomputable def canonicalPartialRepairFunctor (R : A.State → A.State → Prop) :
    A.PartialRepairInterval R ⥤ PartialQuotientRepair A R where
  obj := canonicalPartialRepair R
  map {θ φ} f := (canonicalPartialRepair R θ).factor (canonicalPartialRepair R φ) (by
    rw [canonicalPartialRepair_kernel, canonicalPartialRepair_kernel]
    exact leOfHom f)
  map_id _ := (PartialQuotientRepair.hom_subsingleton _ _).elim _ _
  map_comp _ _ := (PartialQuotientRepair.hom_subsingleton _ _).elim _ _

/-- An interval factor sends the class of each original state to its class in the larger quotient. -/
theorem canonicalPartialRepairFunctor_map_mk (R : A.State → A.State → Prop)
    {θ φ : A.PartialRepairInterval R} (f : θ ⟶ φ) (x : A.State) :
    ((canonicalPartialRepairFunctor R).map f).map.toFun (Quotient.mk (restrictedSetoid θ) x) =
      Quotient.mk (restrictedSetoid φ) x :=
  ((canonicalPartialRepairFunctor R).map f).over x

/-- Theorem 9.20 identifies each repair with the concrete quotient by its calculated kernel. -/
noncomputable def partialRepairKernelIso (R : A.State → A.State → Prop)
    (Q : PartialQuotientRepair A R) :
    Q ≅ canonicalPartialRepair R ⟨Q.kernel, Q.kernel_mem_interval⟩ := by
  let θ : A.PartialRepairInterval R := ⟨Q.kernel, Q.kernel_mem_interval⟩
  have hk : (canonicalPartialRepair R θ).kernel = Q.kernel := canonicalPartialRepair_kernel R θ
  exact ⟨Q.factor _ hk.ge, (canonicalPartialRepair R θ).factor Q hk.le,
    (PartialQuotientRepair.hom_subsingleton _ _).elim _ _,
    (PartialQuotientRepair.hom_subsingleton _ _).elim _ _⟩

/-- The inverse comparison from the kernel quotient sends each class to the original image. -/
theorem partialRepairKernelIso_inv_mk (R : A.State → A.State → Prop)
    (Q : PartialQuotientRepair A R) (x : A.State) :
    (partialRepairKernelIso R Q).inv.map.toFun
      (Quotient.mk (restrictedSetoid (R := R) ⟨Q.kernel, Q.kernel_mem_interval⟩) x) =
      Q.q.toFun x := (partialRepairKernelIso R Q).inv.over x

/-- Theorem 9.20's equivalence includes every noninvertible factor arrow. -/
noncomputable def partialQuotientRepairEquivalence (R : A.State → A.State → Prop) :
    PartialQuotientRepair A R ≌ A.PartialRepairInterval R where
  functor := PartialQuotientRepair.kernelFunctor
  inverse := canonicalPartialRepairFunctor R
  unitIso := NatIso.ofComponents (partialRepairKernelIso R)
    (fun _ => (PartialQuotientRepair.hom_subsingleton _ _).elim _ _)
  counitIso := NatIso.ofComponents
    (fun θ => eqToIso (Subtype.ext (canonicalPartialRepair_kernel R θ)))
    (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Theorem 9.20: the calculated-kernel functor is fully faithful and essentially surjective. -/
theorem partialKernelFunctor_isEquivalence (R : A.State → A.State → Prop) :
    (PartialQuotientRepair.kernelFunctor (A := A) (R := R)).IsEquivalence :=
  (partialQuotientRepairEquivalence R).isEquivalence_functor

/-- Theorem 9.20's interval is inhabited precisely when its endpoints are ordered. -/
theorem partialRepairInterval_nonempty_iff (R : A.State → A.State → Prop) :
    Nonempty (A.PartialRepairInterval R) ↔
      generated A.totalize (A.liftRequirement R) ≤ observationCongruence A.totalize :=
  ⟨fun ⟨θ⟩ => θ.property.1.trans θ.property.2, fun h => ⟨⟨_, le_rfl, h⟩⟩⟩

/-- Theorem 9.20's exact necessary and sufficient existence condition. -/
theorem partialQuotientRepair_nonempty_iff (R : A.State → A.State → Prop) :
    Nonempty (PartialQuotientRepair A R) ↔
      generated A.totalize (A.liftRequirement R) ≤ observationCongruence A.totalize := by
  constructor
  · rintro ⟨Q⟩
    exact Q.kernel_mem_interval.1.trans Q.kernel_mem_interval.2
  · intro h
    exact ⟨canonicalPartialRepair R ⟨_, le_rfl, h⟩⟩

end PartialUnarySystem

end SHIGURE.QuotientsSymmetry
