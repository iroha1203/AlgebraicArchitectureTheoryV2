import Formal.SHIGURE.Part3.QuotientsSymmetry.AbelianKernelLifts
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # The multiplication presentation and the obstruction to a group section

## Implementation notes

`GroupH2` is the explicit quotient of cocycles by coboundaries for the
inhomogeneous kernel-action complex. This presentation keeps the coefficient,
extension and visible-group universes independent. Mathlib's low-degree API
places the ground ring and group in a common universe; the comparison with
integer coefficients therefore uses coefficient and visible groups in `Type`.
In that universe, `compare_factor` constructs an additive equivalence with
mathlib's actual `groupCohomology.H2` and identifies the original factor class.
-/
namespace SHIGURE.AbelianKernelLifts

noncomputable section
attribute [local instance] Graph.toQuiver
universe u v w
variable {A : Type u} {E : Type v} {H : Type w} [AddCommGroup A] [Group E] [Group H]
variable (S : GroupExtension (Multiplicative A) E H)

/-- One vertex with a named loop for each visible group element. -/
def multiplicationGraph (H : Type w) : Graph where
  Vertex := Unit
  Edge := H
  src _ := ()
  dst _ := ()

/-- The loop labeled by one element in the multiplication presentation. -/
def edgePath (g : H) : Path (multiplicationGraph H) () () := appendEdge (multiplicationGraph H) g .nil

/-- The unit and multiplication equations presenting the visible group. -/
def multiplicationLaws (H : Type w) [Group H] : Laws (multiplicationGraph H) where
  Rel := Option (H × H)
  src _ := ()
  dst _ := ()
  lhs
    | none => edgePath 1
    | some (g,h) => appendEdge (multiplicationGraph H) g (edgePath h)
  rhs
    | none => .nil
    | some (g,h) => edgePath (g*h)

/-- The visible edge labels satisfy the multiplication presentation. -/
theorem multiplication_valid : Satisfies (multiplicationLaws H) (id : H → H) := by
  intro f
  cases f <;> simp [multiplicationLaws, edgePath, word_appendEdge, word_nil]

/-- A set-theoretic section based at the unit, as used for the factor set. -/
abbrev Normalized := {r : S.Section // r 1 = 1}

/-- Surjectivity supplies a set section which can be chosen to preserve the unit. -/
theorem normalized_nonempty : Nonempty (Normalized S) := by
  classical
  let r : S.Section :=
    { toFun := fun g => if g = 1 then 1 else S.surjInvRightHom g
      rightInverse_rightHom := fun g => by
        by_cases h : g = 1
        · simp [h]
        · simpa only [if_neg h] using S.surjInvRightHom.rightHom_section g }
  exact ⟨r, by change (if (1 : H) = 1 then (1 : E) else _) = 1; rw [if_pos rfl]⟩

/-- Read a section as a reference lift on each named loop. -/
def sectionReference (r : S.Section) :
    Reference (G := multiplicationGraph H) S id :=
  ⟨r, r.rightInverse_rightHom⟩

/-- The two families of path equations are the unit and product laws on the edge function. -/
private theorem multiplication_law_iff (a : H → E) :
    Satisfies (multiplicationLaws H) a ↔ a 1 = 1 ∧ ∀ g h, a (g*h) = a g * a h := by
  constructor
  · intro ha
    exact ⟨by simpa [multiplicationLaws, edgePath, word_appendEdge, word_nil] using ha none,
      fun g h => by simpa [multiplicationLaws, edgePath, word_appendEdge, word_nil] using
        (ha (some (g,h))).symm⟩
  · rintro ⟨ho, hm⟩ (_ | ⟨g,h⟩) <;> simp [multiplicationLaws, edgePath, word_appendEdge, word_nil, ho, hm]

/-- Lawful lifts of the multiplication presentation are exactly group splittings. -/
theorem multiplication_splittings :
    ∃ T : S.Splitting ≃ Lift (multiplicationLaws H) S id,
      ∀ s g, (T s).1.edge g = s g := by
  let T : S.Splitting ≃ Lift (multiplicationLaws H) S id :=
    { toFun := fun s => ⟨sectionReference S s.toSection,
          (multiplication_law_iff _).2 ⟨map_one s, map_mul s⟩⟩
      invFun := fun t =>
        { toFun := t.1.edge
          map_one' := ((multiplication_law_iff _).1 t.2).1
          map_mul' := ((multiplication_law_iff _).1 t.2).2
          rightInverse_rightHom := t.1.over }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨T, fun _ _ => rfl⟩

/-- The factor set is the original primitive-word defect on each multiplication equation. -/
def factor (r : Normalized S) (p : H × H) : A :=
  delta (multiplicationLaws H) S multiplication_valid (sectionReference S r.1) (some p)

/-- Embedding the factor into the extension recovers the actual group product discrepancy. -/
theorem factor_value (r : Normalized S) (g h : H) :
    S.inl (.ofAdd (factor S r (g,h))) = r.1 g * r.1 h * (r.1 (g*h))⁻¹ := by
  simpa only [multiplicationLaws, sectionReference, edgePath, word_appendEdge, word_nil, mul_one] using
    inl_delta (multiplicationLaws H) S multiplication_valid (sectionReference S r.1) (some (g,h))

/-- The visible group acts on the kernel via conjugation in the extension. -/
def alpha (g : H) : A →+ A := act S (S.surjInvRightHom g)

/-- Any actual lift computes the same visible action on the kernel. -/
theorem alpha_over (e : E) : alpha S (S.rightHom e) = act S e := by
  exact act_independent S (S.surjInvRightHom.rightHom_section _)

/-- Kernel transport composes according to visible multiplication. -/
theorem alpha_mul (g h : H) : alpha S (g*h) = (alpha S g).comp (alpha S h) := by
  let a := S.surjInvRightHom g
  let b := S.surjInvRightHom h
  have he : S.rightHom (a*b) = g*h := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (S.surjInvRightHom.rightHom_section g) (S.surjInvRightHom.rightHom_section h)
  rw [← he, alpha_over]
  ext k
  exact act_mul_apply S a b k

/-- For the group sections of §9.7, lifting the unit by the unit gives the identity law for the
action on the abelian kernel. -/
theorem alpha_one : alpha S 1 = AddMonoidHom.id A := by
  rw [← map_one S.rightHom, alpha_over]
  ext k
  exact act_one_apply S k

/-- Degree zero differential with the target-minus-source sign used by the vertex action. -/
def groupD0 : A →+ (H → A) where
  toFun k g := k - alpha S g k
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; simp [add_sub_add_comm]

/-- Inhomogeneous degree one coboundary on visible-group cochains. -/
def groupD1 : (H → A) →+ (H × H → A) where
  toFun b p := b p.1 + alpha S p.1 (b p.2) - b (p.1 * p.2)
  map_zero' := by ext; simp
  map_add' := by intro a b; ext p; simp only [Pi.add_apply, map_add]; abel

/-- Inhomogeneous degree two coboundary on visible-group cochains. -/
def groupD2 : (H × H → A) →+ (H × H × H → A) where
  toFun c p := alpha S p.1 (c p.2) - c (p.1*p.2.1,p.2.2) +
    c (p.1,p.2.1*p.2.2) - c (p.1,p.2.1)
  map_zero' := by ext; simp
  map_add' := by intro a b; ext p; simp [add_sub_add_comm, add_add_add_comm]

/-- Reading a chosen section computes the visible conjugation action at its label. -/
private theorem alpha_section (r : S.Section) (g : H) : alpha S g = act S (r g) := by
  simpa only [r.rightHom_section] using alpha_over S (r g)

/-- The multiplication component of the graph differential gives the group coboundary. -/
theorem groupD1_from_paths (r : Normalized S) (b : H → A) (g h : H) :
    groupD1 S b (g,h) =
      d1 (multiplicationLaws H) S (sectionReference S r.1).edge b (some (g,h)) := by
  rw [d1_apply (multiplicationLaws H) S (sectionReference S r.1).edge b (some (g,h))]
  simp [groupD1, multiplicationLaws, edgePath, phi_appendEdge, phi_nil, sectionReference,
    alpha_section S r.1]

/-- The degree-two differential annihilates degree-one coboundaries. -/
theorem groupD2_groupD1 : (groupD2 S).comp (groupD1 S) = 0 := by
  ext b ⟨g,h,j⟩
  change alpha S g (b h + alpha S h (b j) - b (h*j)) -
    (b (g*h) + alpha S (g*h) (b j) - b ((g*h)*j)) +
    (b g + alpha S g (b (h*j)) - b (g*(h*j))) - (b g + alpha S g (b h) - b (g*h)) = 0
  rw [map_sub, map_add, alpha_mul, AddMonoidHom.comp_apply, mul_assoc]
  abel

/-- Associativity of the original extension makes the factor set a two-cocycle. -/
theorem factor_cocycle (r : Normalized S) : factor S r ∈ (groupD2 S).ker := by
  change groupD2 S (factor S r) = 0
  funext ⟨g,h,j⟩
  have he : alpha S g (factor S r (h,j)) + factor S r (g,h*j) =
      factor S r (g*h,j) + factor S r (g,h) := by
    -- Commute the kernel terms on the right to expose associativity in the extension.
    rw [add_comm (factor S r (g*h,j))]
    apply Multiplicative.ofAdd.injective
    apply S.inl_injective
    simp only [ofAdd_add, map_mul, alpha_section S r.1, inl_act, factor_value, mul_assoc,
      inv_mul_cancel_left]
  change alpha S g (factor S r (h,j)) - factor S r (g*h,j) +
    factor S r (g,h*j) - factor S r (g,h) = 0
  rw [sub_add_eq_add_sub, he]
  abel

/-- Degree-two coboundaries considered as a subgroup of cocycles. -/
def groupBoundaries2 : AddSubgroup (groupD2 S).ker :=
  (groupD1 S).range.comap (groupD2 S).ker.subtype

/-- Degree-two cohomology of the inhomogeneous cochain complex of the kernel action. -/
abbrev GroupH2 := (groupD2 S).ker ⧸ groupBoundaries2 S

/-- The degree-two cohomology class represented by the original factor set. -/
def factorClass (r : Normalized S) : GroupH2 S :=
  QuotientAddGroup.mk (⟨factor S r, factor_cocycle S r⟩ : (groupD2 S).ker)

/-- The unit law has zero defect at a normalized reference. -/
private theorem unit_defect (r : Normalized S) :
    delta (multiplicationLaws H) S multiplication_valid (sectionReference S r.1) none = 0 := by
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  rw [inl_delta]
  simp [multiplicationLaws, edgePath, word_appendEdge, word_nil, sectionReference, r.2]

/-- The correction equation on the unit and product laws splits into its two components. -/
private theorem multiplication_solution_iff (r : Normalized S) (b : H → A) :
    d1 (multiplicationLaws H) S (sectionReference S r.1).edge b =
      -delta (multiplicationLaws H) S multiplication_valid (sectionReference S r.1) ↔
    b 1 = 0 ∧ groupD1 S b = -factor S r := by
  have hu : d1 (multiplicationLaws H) S (sectionReference S r.1).edge b none = b 1 := by
    rw [d1_apply (multiplicationLaws H) S (sectionReference S r.1).edge b none]
    simp [multiplicationLaws, edgePath, phi_appendEdge, phi_nil]
  constructor
  · intro hb
    exact ⟨by simpa only [hu, Pi.neg_apply, unit_defect, neg_zero] using congrFun hb none,
      funext fun ⟨g,h⟩ => (groupD1_from_paths S r b g h).trans (congrFun hb (some (g,h)))⟩
  · rintro ⟨h1,hm⟩
    funext f
    rcases f with _ | ⟨g,h⟩
    · rw [hu, Pi.neg_apply, unit_defect, neg_zero, h1]
    · exact (groupD1_from_paths S r b g h).symm.trans (congrFun hm (g,h))

/-- Normalized one-cochains canceling the factor set parameterize all actual splittings. -/
theorem splitting_solutions (r : Normalized S) :
    ∃ T : {b : H → A // b 1 = 0 ∧ groupD1 S b = -factor S r} ≃ S.Splitting,
      ∀ b g, T b g = S.inl (.ofAdd (b.1 g)) * r.1 g := by
  obtain ⟨F,hF⟩ := solutions (multiplicationLaws H) S multiplication_valid (sectionReference S r.1)
  obtain ⟨J,hJ⟩ := multiplication_splittings S
  let C := Equiv.subtypeEquivRight fun b => (multiplication_solution_iff S r b).symm
  refine ⟨(C.trans F).trans J.symm, fun b g => ?_⟩
  let t := F (C b)
  change J.symm t g = _
  rw [← hJ, J.apply_symm_apply]
  exact congrArg (fun a : Reference (G := multiplicationGraph H) S id => a.edge g) (hF (C b))

/-- Evaluating a degree-one differential on two identities recovers the unit coefficient. -/
private theorem groupD1_unit (b : H → A) : groupD1 S b (1,1) = b 1 := by
  simp [groupD1, alpha_one]

/-- The normalized factor vanishes on the pair of identities. -/
private theorem factor_unit (r : Normalized S) : factor S r (1,1) = 0 := by
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  simp [factor_value, r.2]

/-- A group splitting exists exactly when the extension class vanishes. -/
theorem splitting_iff (r : Normalized S) : Nonempty S.Splitting ↔ factorClass S r = 0 := by
  obtain ⟨T,_⟩ := splitting_solutions S r
  rw [factorClass, QuotientAddGroup.eq_zero_iff]
  change Nonempty S.Splitting ↔ ∃ b, groupD1 S b = factor S r
  constructor
  · rintro ⟨t⟩
    let b := T.symm t
    exact ⟨-b.1, by rw [map_neg, b.2.2, neg_neg]⟩
  · rintro ⟨b,hb⟩
    have ho : b 1 = 0 := by
      simpa only [groupD1_unit, factor_unit] using congrFun hb (1,1)
    exact ⟨T ⟨-b, by simp [ho], by rw [map_neg, hb]⟩⟩

/-- Every normalized section represents the same extension class. -/
theorem factorClass_independent (r t : Normalized S) : factorClass S r = factorClass S t := by
  obtain ⟨b,hb,_⟩ := unique_reference_correction S (sectionReference S r.1) (sectionReference S t.1)
  have hd := delta_correct (multiplicationLaws H) S multiplication_valid (sectionReference S r.1) b
  rw [hb] at hd
  have ht : factor S t = factor S r + groupD1 S b := by
    funext ⟨g,h⟩
    simpa only [Pi.add_apply, groupD1_from_paths S r] using congrFun hd (some (g,h))
  symm
  rw [factorClass, factorClass, QuotientAddGroup.eq_iff_sub_mem]
  change ∃ b', groupD1 S b' = factor S t - factor S r
  exact ⟨b, by rw [ht, add_sub_cancel_left]⟩

/-- At a homomorphic reference the multiplication defect is identically zero. -/
private theorem splitting_factor (s : S.Splitting) :
    factor S ⟨s.toSection, map_one s⟩ = 0 := by
  funext ⟨g,h⟩
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  rw [factor_value]
  change s g * s h * (s (g*h))⁻¹ = S.inl 1
  rw [map_mul, mul_inv_cancel, map_one]

/-- Choosing one splitting identifies cocycles with splittings by their actual values. -/
private theorem splitting_chart (s : S.Splitting) :
    ∃ F : (groupD1 S).ker ≃ S.Splitting, ∀ z g, F z g = S.inl (.ofAdd (z.1 g)) * s g := by
  let r : Normalized S := ⟨s.toSection, map_one s⟩
  obtain ⟨T,hT⟩ := splitting_solutions S r
  have hf : factor S r = 0 := splitting_factor S s
  have iff' (b : H → A) : b ∈ (groupD1 S).ker ↔ b 1 = 0 ∧ groupD1 S b = -factor S r := by
    rw [hf, neg_zero]
    change groupD1 S b = 0 ↔ _
    exact ⟨fun hb => ⟨(groupD1_unit S b).symm.trans (congrFun hb (1,1)), hb⟩, And.right⟩
  let C := Equiv.subtypeEquivRight iff'
  exact ⟨C.trans T, fun z g => hT (C z) g⟩

/-- The kernel one-cocycles act simply transitively on the nonempty set of group splittings. -/
theorem splittings_torsor (s : S.Splitting) :
    ∃ T : AddTorsor (groupD1 S).ker S.Splitting,
      ∀ z t g, T.vadd z t g = S.inl (.ofAdd (z.1 g)) * t g := by
  obtain ⟨F,hF⟩ := splitting_chart S s
  refine ⟨chartTorsor F, fun z t g => ?_⟩
  obtain ⟨w,rfl⟩ := F.surjective t
  change F (z + F.symm (F w)) g = _
  rw [F.symm_apply_apply, hF, hF]
  change S.inl (.ofAdd (z.1 g + w.1 g)) * s g = _
  rw [ofAdd_add, map_mul, mul_assoc]

/-- Degree-one coboundaries considered as a subgroup of cocycles. -/
def groupBoundaries1 : AddSubgroup (groupD1 S).ker :=
  (groupD0 S).range.comap (groupD1 S).ker.subtype

/-- The degree-zero differential produces conjugation of every splitting value. -/
private theorem gauge_value (t : S.Splitting) (k : A) (g : H) :
    S.inl (.ofAdd (groupD0 S k g)) * t g = S.inl (.ofAdd k) * t g * (S.inl (.ofAdd k))⁻¹ := by
  have hg := gauge_correction S (sectionReference S t.toSection) 0 (fun _ => k) g
  simp only [zero_add, correct_zero] at hg
  change S.inl (.ofAdd (k - alpha S g k)) * t g = _
  rw [alpha_section S t.toSection]
  exact hg

/-- Coordinates in a splitting chart differ by a degree-zero differential exactly under conjugation. -/
private theorem chart_conj_iff (s : S.Splitting) (F : (groupD1 S).ker ≃ S.Splitting)
    (hF : ∀ z g, F z g = S.inl (.ofAdd (z.1 g)) * s g) (z w : (groupD1 S).ker) :
    S.IsConj (F z) (F w) ↔ (QuotientAddGroup.mk z : _ ⧸ groupBoundaries1 S) =
      QuotientAddGroup.mk w := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change S.IsConj (F z) (F w) ↔ ∃ k, groupD0 S k = z.1 - w.1
  have hp (k : A) (g : H) : F z g = S.inl (.ofAdd k) * F w g * (S.inl (.ofAdd k))⁻¹ ↔
      groupD0 S k g = z.1 g - w.1 g := by
    rw [← gauge_value, hF, hF, ← mul_assoc, ← map_mul, ← ofAdd_add,
      mul_left_inj, S.inl_injective.eq_iff, Multiplicative.ofAdd.injective.eq_iff,
      eq_sub_iff_add_eq, eq_comm]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n.toAdd, funext fun g => (hp n.toAdd g).1 (congrFun hn g)⟩
  · rintro ⟨k,hk⟩
    exact ⟨.ofAdd k, funext fun g => (hp k g).2 (congrFun hk g)⟩

/-- First cohomology acts simply transitively on kernel-conjugacy classes of splittings. -/
theorem conjugacy_torsor (s : S.Splitting) :
    ∃ T : AddTorsor ((groupD1 S).ker ⧸ groupBoundaries1 S) S.ConjClasses,
      ∀ (z : (groupD1 S).ker) (t t' : S.Splitting),
        (∀ g, t' g = S.inl (.ofAdd (z.1 g)) * t g) →
        T.vadd (QuotientAddGroup.mk z) (Quotient.mk _ t) = Quotient.mk _ t' := by
  obtain ⟨F,hF⟩ := splitting_chart S s
  let Q := (groupD1 S).ker ⧸ groupBoundaries1 S
  let f : Q → S.ConjClasses := Quotient.lift (fun z => Quotient.mk _ (F z))
    fun z w h => Quotient.sound ((chart_conj_iff S s F hF z w).2 (Quotient.sound h))
  let J : Q ≃ S.ConjClasses := Equiv.ofBijective f ⟨by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ z w => exact fun he => (chart_conj_iff S s F hF z w).1 (Quotient.exact he), by
    intro q
    induction q using Quotient.inductionOn with
    | _ t => obtain ⟨w,rfl⟩ := F.surjective t; exact ⟨QuotientAddGroup.mk w,rfl⟩⟩
  refine ⟨chartTorsor J, fun z t t' ht => ?_⟩
  obtain ⟨w,rfl⟩ := F.surjective t
  have hw : J (QuotientAddGroup.mk w) = Quotient.mk _ (F w) := rfl
  change J (QuotientAddGroup.mk z + J.symm _) = _
  rw [← hw, J.symm_apply_apply]
  change Quotient.mk _ (F (z+w)) = _
  apply congrArg (Quotient.mk _)
  apply DFunLike.ext
  intro g
  rw [ht, hF, hF]
  change S.inl (.ofAdd (z.1 g + w.1 g)) * s g = _
  rw [ofAdd_add, map_mul, mul_assoc]

/-- The kernel elements fixing an actual splitting are its degree-zero cocycles. -/
theorem splitting_stabilizer (s : S.Splitting) (k : A) :
    (∀ g, S.inl (.ofAdd k) * s g * (S.inl (.ofAdd k))⁻¹ = s g) ↔ k ∈ (groupD0 S).ker := by
  change _ ↔ groupD0 S k = 0
  constructor
  · intro h
    funext g
    apply Multiplicative.ofAdd.injective
    apply S.inl_injective
    apply mul_right_cancel (b := s g)
    rw [gauge_value, h]
    simp
  · intro hk g
    rw [← gauge_value, hk]
    simp

section MathlibComparison
variable {M G : Type} {F : Type v} [AddCommGroup M] [Group F] [Group G]
variable (X : GroupExtension (Multiplicative M) F G)

/-- The integral representation of the visible group on additive kernel coordinates. -/
def coefficientRep : Rep ℤ G := Rep.of
  { toFun := fun g => (alpha X g).toIntLinearMap
    map_one' := by ext m; exact DFunLike.congr_fun (alpha_one X) m
    map_mul' := by intro g h; ext m; exact DFunLike.congr_fun (alpha_mul X g h) m }

/-- The vertex differential is the negative of mathlib's degree-zero group differential. -/
theorem compare_d0 (k : M) (g : G) :
    groupD0 X k g = -(groupCohomology.d₀₁ (coefficientRep X) k g) := by
  change k - alpha X g k = -(alpha X g k - k)
  rw [neg_sub]

/-- The degree-one differential agrees with mathlib on each cochain. -/
theorem compare_d1 (b : G → M) :
    groupD1 X b = groupCohomology.d₁₂ (coefficientRep X) b := by
  funext ⟨g,h⟩
  change b g + alpha X g (b h) - b (g*h) = alpha X g (b h) - b (g*h) + b g
  abel

/-- The degree-two differential agrees with mathlib on each cochain. -/
theorem compare_d2 (c : G × G → M) :
    groupD2 X c = groupCohomology.d₂₃ (coefficientRep X) c := by
  rfl

/-- A concrete two-cocycle gives a mathlib two-cocycle with the same values. -/
private def toMathlibCocycles : (groupD2 X).ker →+ groupCohomology.cocycles₂ (coefficientRep X) where
  toFun c := ⟨c.1, (compare_d2 X c.1).symm.trans c.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Identify the extension class with its image in mathlib's group cohomology. -/
theorem compare_factor (r : Normalized X) :
    ∃ i : GroupH2 X ≃+ groupCohomology.H2 (coefficientRep X),
      ∃ c : groupCohomology.cocycles₂ (coefficientRep X),
        c.1 = factor X r ∧ i (factorClass X r) = groupCohomology.H2π _ c := by
  let R := coefficientRep X
  let P : (groupD2 X).ker →+ groupCohomology.H2 R :=
    (groupCohomology.H2π R).hom.toAddMonoidHom.comp (toMathlibCocycles X)
  have hs : Function.Surjective P := by
    intro q
    refine groupCohomology.H2_induction_on q fun c => ?_
    exact ⟨⟨c.1, (compare_d2 X c.1).trans c.2⟩, rfl⟩
  have hk : groupBoundaries2 X = P.ker := by
    ext c
    change (∃ b, groupD1 X b = c.1) ↔ groupCohomology.H2π R (toMathlibCocycles X c) = 0
    rw [groupCohomology.H2π_eq_zero_iff]
    change _ ↔ ∃ b, groupCohomology.d₁₂ R b = c.1
    exact exists_congr fun b => by rw [compare_d1]
  exact ⟨QuotientAddGroup.liftEquiv _ hs hk, toMathlibCocycles X ⟨_,factor_cocycle X r⟩, rfl,rfl⟩
end MathlibComparison

variable (π : E →* H) (B : Subgroup H)

/-- Restrict the actual projection to the preimage of a visible subgroup. -/
def restrictedProjection : B.comap π →* B where
  toFun x := ⟨π x, x.2⟩
  map_one' := Subtype.ext (map_one π)
  map_mul' x y := Subtype.ext (map_mul π x.val y.val)

/-- The restricted projection is surjective precisely over liftable visible elements. -/
theorem restricted_surjective : Function.Surjective (restrictedProjection π B) ↔ B ≤ π.range := by
  constructor
  · intro hs g hg
    obtain ⟨x, hx⟩ := hs ⟨g,hg⟩
    exact ⟨x.1, congrArg Subtype.val hx⟩
  · intro h g
    obtain ⟨x,hx⟩ := h g.2
    exact ⟨⟨x, by change π x ∈ B; rw [hx]; exact g.2⟩, Subtype.ext hx⟩

/-- A visible element outside the image precludes a group section. -/
theorem no_section_of_not_liftable (hn : ¬ B ≤ π.range) :
    ¬ ∃ s : B →* B.comap π, (restrictedProjection π B).comp s = MonoidHom.id B := by
  rintro ⟨s, hs⟩
  apply hn ((restricted_surjective π B).1 ?_)
  exact fun g => ⟨s g, DFunLike.congr_fun hs g⟩

/-- The original kernel embeds in the preimage of every visible subgroup. -/
def restrictionInclusion : π.ker →* B.comap π where
  toFun x := ⟨x, by change π x ∈ B; rw [show π x = 1 from x.2]; exact B.one_mem⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restriction to a visible subgroup preserves the actual kernel. -/
theorem restriction_exact : (restrictionInclusion π B).range = (restrictedProjection π B).ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact Subtype.ext y.2
  · intro hx
    have hk : π x.1 = 1 := congrArg Subtype.val (show restrictedProjection π B x = 1 from hx)
    exact ⟨⟨x.1, hk⟩, Subtype.ext rfl⟩

/-- The exact extension for a visible subgroup of liftable changes. -/
def restrictionExtension (hB : B ≤ π.range) : GroupExtension π.ker (B.comap π) B where
  inl := restrictionInclusion π B
  rightHom := restrictedProjection π B
  inl_injective := fun _ _ h => Subtype.ext (congrArg (fun x : B.comap π => x.val) h)
  range_inl_eq_ker_rightHom := restriction_exact π B
  rightHom_surjective := (restricted_surjective π B).2 hB

end
end SHIGURE.AbelianKernelLifts
