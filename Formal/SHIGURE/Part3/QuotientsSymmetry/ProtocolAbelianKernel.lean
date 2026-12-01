import Formal.SHIGURE.Part3.QuotientsSymmetry.AbelianKernelSections
import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyLifts

/-! # Abelian-kernel section classification on the original protocol projection

Section 9.7 restricts the group of actual protocol changes from Proposition 9.14 to the
preimage of a visible subgroup. Restricting the codomain leaves the vertical kernel intact.
The additive coordinates below retain its original inclusion into the group of changes.
-/
namespace SHIGURE.Holonomy
open AbelianKernelLifts
noncomputable section
universe u v w t
variable {V : Type u} [Quiver.{v} V] {R : Law V} {G : Type t} [Group G]
variable (X : Model R) (A : Visible R G) (B : Subgroup G)

/-- An unliftable visible element of the protocol obstructs every group section. -/
theorem protocol_no_section (hn : ¬ B ≤ Liftable X A) :
    ¬ ∃ s : B →* B.comap (projection X A),
      (restrictedProjection (projection X A) B).comp s = MonoidHom.id B :=
  no_section_of_not_liftable _ _ hn

variable [IsMulCommutative (Vertical X A)]

/-- The original change group over the subgroup, with its vertical kernel in additive coordinates. -/
abbrev protocolExtension (hB : B ≤ Liftable X A) :
    GroupExtension (Multiplicative (Additive (Vertical X A))) (B.comap (projection X A)) B :=
  restrictionExtension (projection X A) B hB

variable (hB : B ≤ Liftable X A)

/-- The restricted protocol projection splits exactly when its extension class vanishes. -/
theorem protocol_section_iff (r : Normalized (protocolExtension X A B hB)) :
    Nonempty (protocolExtension X A B hB).Splitting ↔ factorClass _ r = 0 :=
  splitting_iff _ r

/-- The protocol obstruction class is independent of the normalized choice of changes. -/
theorem protocol_class_independent (r t : Normalized (protocolExtension X A B hB)) :
    factorClass _ r = factorClass _ t := factorClass_independent _ r t

/-- The multiplication defect used in §9.7 is the discrepancy of the very same
normalized changes from §9.5, viewed in the restricted change group. -/
theorem protocol_factor_eq_defect (r : Normalized (protocolExtension X A B hB)) (g h : B) :
    let S := protocolExtension X A B hB
    let t : NormalizedSection S.rightHom := ⟨r.1, r.1.rightInverse_rightHom, r.2⟩
    S.inl (.ofAdd (factor S r (g, h))) = (defect S.rightHom t g h).1 :=
  factor_value _ r g h

/-- The inhomogeneous differentials of the vertical action compose to zero, so the
protocol factor represents a class in degree two. -/
theorem protocol_d2_d1 :
    let S := protocolExtension X A B hB
    (groupD2 S).comp (groupD1 S) = 0 :=
  groupD2_groupD1 _

/-- The actual homomorphisms into the restricted change group satisfying the right inverse
equation, including when the visible subgroup contains an unliftable element. -/
abbrev ProtocolSection := {s : B →* B.comap (projection X A) //
  (restrictedProjection (projection X A) B).comp s = MonoidHom.id B}

/-- Bundling the right inverse equation as a splitting preserves the underlying change at
every visible element. -/
def protocolSectionEquiv :
    ProtocolSection X A B ≃ (protocolExtension X A B hB).Splitting where
  toFun s := ⟨s.1, fun g => DFunLike.congr_fun s.2 g⟩
  invFun s := ⟨s.toMonoidHom, s.rightHom_comp_splitting⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For any choice of normalized lifts, the original homomorphism equation is solvable if
and only if its factor class vanishes. -/
theorem protocol_hom_section_iff_at (r : Normalized (protocolExtension X A B hB)) :
    (∃ s : B →* B.comap (projection X A),
      (restrictedProjection (projection X A) B).comp s = MonoidHom.id B) ↔
    factorClass _ r = 0 := by
  rw [← protocol_section_iff X A B hB r]
  exact ⟨fun ⟨s, hs⟩ => ⟨protocolSectionEquiv X A B hB ⟨s, hs⟩⟩,
    fun ⟨s⟩ => ⟨s.toMonoidHom, s.rightHom_comp_splitting⟩⟩

/-- Over a liftable subgroup, the original homomorphism equation has a solution precisely
when the class vanishes at every reference. Surjectivity supplies a normalized reference
for the reverse implication. -/
theorem protocol_hom_section_iff :
    (∃ s : B →* B.comap (projection X A),
      (restrictedProjection (projection X A) B).comp s = MonoidHom.id B) ↔
    ∀ r : Normalized (protocolExtension X A B hB), factorClass _ r = 0 := by
  constructor
  · exact fun hs r => (protocol_hom_section_iff_at X A B hB r).1 hs
  · intro hc
    obtain ⟨r⟩ := normalized_nonempty (protocolExtension X A B hB)
    exact (protocol_hom_section_iff_at X A B hB r).2 (hc r)

/-- Cocycles classify actual protocol sections, cohomology their conjugacy classes and stabilizers. -/
theorem protocol_section_classification (s : (protocolExtension X A B hB).Splitting) :
    let S := protocolExtension X A B hB
    (∃ T : AddTorsor (groupD1 S).ker S.Splitting,
      ∀ z t g, T.vadd z t g = S.inl (.ofAdd (z.1 g)) * t g) ∧
    (∃ T : AddTorsor ((groupD1 S).ker ⧸ groupBoundaries1 S) S.ConjClasses,
      ∀ (z : (groupD1 S).ker) (t t' : S.Splitting),
        (∀ g, t' g = S.inl (.ofAdd (z.1 g)) * t g) →
        T.vadd (QuotientAddGroup.mk z) (Quotient.mk _ t) = Quotient.mk _ t') ∧
    (∀ k : Additive (Vertical X A), (∀ g, S.inl (.ofAdd k) * s g * (S.inl (.ofAdd k))⁻¹ = s g) ↔
      k ∈ (groupD0 S).ker) :=
  ⟨splittings_torsor _ s, conjugacy_torsor _ s, splitting_stabilizer _ s⟩

/-- Pull back kernel conjugacy along the value-preserving comparison with splittings. -/
def protocolSectionConjugacy : Setoid (ProtocolSection X A B) :=
  Setoid.comap (protocolSectionEquiv X A B hB) (GroupExtension.IsConj.setoid _)

omit [IsMulCommutative (Vertical X A)] in
/-- Two right inverses represent the same class exactly when one vertical change
conjugates their values simultaneously in the original group of changes. -/
theorem protocol_conjugacy_iff (s t : ProtocolSection X A B) :
    (protocolSectionConjugacy X A B hB).r s t ↔
      ∃ k : Vertical X A, ∀ g, (s.1 g).1 = k.1 * (t.1 g).1 * k.1⁻¹ := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, fun g => congrArg Subtype.val (congrFun hk g)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, funext fun g => Subtype.ext (hk g)⟩

/-- Transport a torsor along a value-preserving equivalence, retaining the action formula. -/
private def pullbackTorsor {D P Q : Type*} [AddGroup D] (e : P ≃ Q) (T : AddTorsor D Q) :
    AddTorsor D P where
  vadd z p := e.symm (T.vadd z (e p))
  vsub p q := T.vsub (e p) (e q)
  nonempty := T.nonempty.map e.symm
  zero_vadd p := (congrArg e.symm (T.zero_vadd (e p))).trans (e.symm_apply_apply p)
  add_vadd z w p := by
    change e.symm (T.vadd (z + w) (e p)) = e.symm (T.vadd z (e (e.symm _)))
    rw [e.apply_symm_apply]
    exact congrArg e.symm (T.add_vadd z w (e p))
  vsub_vadd' p q := by
    change e.symm (T.vadd (T.vsub (e p) (e q)) (e q)) = p
    exact (congrArg e.symm (T.vsub_vadd' (e p) (e q))).trans (e.symm_apply_apply p)
  vadd_vsub' z p := by
    change T.vsub (e (e.symm (T.vadd z (e p)))) (e p) = z
    rw [e.apply_symm_apply]
    exact T.vadd_vsub' z (e p)

/-- On the original right inverses and their actual vertical-conjugacy classes, the two
torsor actions are multiplication by cocycle values in the change group. The last
equivalence computes the stabilizer of the given right inverse in that same group. -/
theorem protocol_hom_classification (s : ProtocolSection X A B) :
    let S := protocolExtension X A B hB
    let C := protocolSectionConjugacy X A B hB
    (∃ T : AddTorsor (groupD1 S).ker (ProtocolSection X A B),
      ∀ z t g, ((T.vadd z t).1 g).1 = (z.1 g).toMul.1 * (t.1 g).1) ∧
    (∃ T : AddTorsor ((groupD1 S).ker ⧸ groupBoundaries1 S) (Quotient C),
      ∀ (z : (groupD1 S).ker) (t t' : ProtocolSection X A B),
        (∀ g, (t'.1 g).1 = (z.1 g).toMul.1 * (t.1 g).1) →
        T.vadd (QuotientAddGroup.mk z) (Quotient.mk C t) = Quotient.mk C t') ∧
    (∀ k : Vertical X A, (∀ g, k.1 * (s.1 g).1 * k.1⁻¹ = (s.1 g).1) ↔
      Additive.ofMul k ∈ (groupD0 S).ker) := by
  let S := protocolExtension X A B hB
  let e := protocolSectionEquiv X A B hB
  let C := protocolSectionConjugacy X A B hB
  let q : Quotient C ≃ S.ConjClasses := Quotient.congr e fun _ _ => Iff.rfl
  obtain ⟨⟨TZ, hZ⟩, ⟨TH, hH⟩, hStab⟩ := protocol_section_classification X A B hB (e s)
  refine ⟨⟨pullbackTorsor e TZ, ?_⟩, ⟨pullbackTorsor q TH, ?_⟩, ?_⟩
  · exact fun z t g => congrArg Subtype.val (hZ z (e t) g)
  · intro z t t' ht
    apply q.injective
    change q (q.symm (TH.vadd _ (Quotient.mk _ (e t)))) = Quotient.mk _ (e t')
    rw [q.apply_symm_apply]
    exact hH z (e t) (e t') (fun g => Subtype.ext (ht g))
  · intro k
    rw [← hStab (Additive.ofMul k)]
    exact ⟨fun hk g => Subtype.ext (hk g), fun hk g => congrArg Subtype.val (hk g)⟩

end
end SHIGURE.Holonomy
