import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedComparisonRecovery

/-! # Comparisons with the two endpoints held strictly fixed -/

universe j h u v

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges NativeFixedReduct

/-- Theorem 7.6. Over both identity legs there is exactly one comparison
when the changes agree, and no identification of distinct changes. -/
theorem identityComparison_iff {J : Type j} [Category.{h} J]
    {F : TheorySemantics.{j,h,u,v} J} {D : Type*} [Category* D]
    (p : TotalCategory F ⥤ D) (d : D) {A B : p.Fiber d} (H K : A ⟶ B) :
    (∃! e : change _ H ⟶ change _ K, e.iso.hom.left.val = 𝟙 A.val ∧
      e.iso.hom.right.val = 𝟙 B.val) ↔ H = K := by
  let c : TotalComparisonData F A.val B.val A.val B.val :=
    ⟨TotalEndpointIso.ofIso (Iso.refl _), TotalEndpointIso.ofIso (Iso.refl _)⟩
  have left : c.source.toHom = 𝟙 A.val :=
    congrArg Iso.hom (TotalEndpointIso.toIso_ofIso (Iso.refl A.val))
  have right : c.target.toHom = 𝟙 B.val :=
    congrArg Iso.hom (TotalEndpointIso.toIso_ofIso (Iso.refl B.val))
  have fixed (X : p.Fiber d) : Fixes p X X (𝟙 X.val) :=
    (fixes_iff p X X _).2 (𝟙 X : X ⟶ X).property
  rw [← left, ← right]
  refine (fixedComparison_iff p d (change _ H) (change _ K) c).trans ?_
  change (c.Square H.val K.val ∧ Fixes p A A c.source.toHom ∧
    Fixes p B B c.target.toHom) ↔ _
  rw [c.square_iff, left, right, Category.id_comp, Category.comp_id]
  exact ⟨fun h => Subtype.ext h.1.symm,
    fun h => ⟨congrArg Subtype.val h.symm, fixed A, fixed B⟩⟩

/-- Theorem 7.6. Existence alone over the two identities forces strict
equality of both changes, including their original theory arrows. -/
theorem eq_of_identityComparison {J : Type j} [Category.{h} J]
    {F : TheorySemantics.{j,h,u,v} J} {D : Type*} [Category* D]
    (p : TotalCategory F ⥤ D) (d : D) {A B : p.Fiber d} (H K : A ⟶ B)
    (e : change _ H ⟶ change _ K) (hl : e.iso.hom.left.val = 𝟙 A.val)
    (hr : e.iso.hom.right.val = 𝟙 B.val) : H = K := by
  refine (identityComparison_iff p d H K).1 ⟨e, ⟨hl, hr⟩, ?_⟩
  rintro f ⟨l, r⟩
  apply Core.hom_ext
  apply Arrow.hom_ext
  · exact Subtype.ext (l.trans hl.symm)
  · exact Subtype.ext (r.trans hr.symm)

end SHIGURE.PolynomialRealizations.FixedShared
