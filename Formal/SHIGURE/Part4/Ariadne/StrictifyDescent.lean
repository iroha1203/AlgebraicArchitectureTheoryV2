import Formal.SHIGURE.Part4.Ariadne.StrictifyAgreement
import Formal.SHIGURE.Part4.Ariadne.StrictifyNecessary
import Formal.SHIGURE.Part4.Ariadne.PatchGluing

/-! # Effectivity of the triple cocycle in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Strictify
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {J : Type o} {P : Closed K} {U : J → Closed K} {H : Frame K R} {L : Layout K}

namespace Family

/-- Glue the aligned family, retaining the specified comparisons on every overlap.
This proof also works without the finiteness condition on the cover. -/
theorem effective (L : Layout K) (T : Family H L.P U) (c : Closed.Covers U)
    (ht : T.Cocycle) :
    ∃ (D : Repair H L Set.univ) (e : ∀ i, T.obj i ≅ LocalRepair.ofGlobal D (U i)),
      ∀ (i j : J) (x : V) (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices),
        (e i).hom.app ⟨x, hi⟩ = (e j).hom.app ⟨x, hj⟩ * (T.link i j).hom.app ⟨x, hi, hj⟩ := by
  obtain ⟨D, hd, _⟩ := Patch.glue_repairs L U c (T.aligned c) (T.strict c ht)
  refine ⟨D, fun i => asIso (T.alignment c i) ≪≫ eqToIso (hd i).symm, ?_⟩
  intro i j x hi hj
  simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, LocalReident.comp_app,
    LocalReident.eqToHom_app, one_mul]
  exact T.triangle_app c ht i j x hi hj

/-- On every finite closed cover, the cocycle condition is necessary and sufficient
for recovering all the specified local identifications by a global repair. -/
theorem finite_iff (L : Layout K) (T : Family H L.P U) (c : Closed.FiniteCover U) :
    T.Cocycle ↔ ∃ (D : Repair H L Set.univ) (e : ∀ i, T.obj i ≅ LocalRepair.ofGlobal D (U i)),
      ∀ (i j : J) (x : V) (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices),
        (e i).hom.app ⟨x, hi⟩ = (e j).hom.app ⟨x, hj⟩ * (T.link i j).hom.app ⟨x, hi, hj⟩ :=
  ⟨effective L T c.2, fun ⟨D, e, h⟩ => necessary L T D e h⟩

end Family
end SHIGURE.Ariadne.Strictify
