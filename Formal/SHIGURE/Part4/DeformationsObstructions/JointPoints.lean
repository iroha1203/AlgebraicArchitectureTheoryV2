import Formal.SHIGURE.Part4.DeformationsObstructions.JointFamily

/-!
# Common solutions as points of the classical intersection (Theorem 12.9)

The point of the common ambient ring is retained, so both original
families use exactly the same evaluation on shared coordinates.
-/

noncomputable section
namespace SHIGURE.LawIntersection.Family
universe u
variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] (F G : Family k B)
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Ambient points satisfying every original equality of both families. -/
abbrev Solutions (R : Type u) [CommRing R] [Algebra k R] :=
  {p : B →ₐ[k] R // F.laws.Holds (fun j x => p (F.data j x)) ∧
    G.laws.Holds (fun j x => p (G.data j x))}

/-- The two simultaneous tests reduce to the vanishing of the sum ideal. -/
theorem test (p : B →ₐ[k] R) :
    F.laws.Holds (fun j x => p (F.data j x)) ∧ G.laws.Holds (fun j x => p (G.data j x)) ↔
    F.ideal ⊔ G.ideal ≤ RingHom.ker p := by
  rw [F.holds_iff, G.holds_iff, sup_le_iff]

/-- Restrict a point along the classical quotient map. -/
def readPoint (p : (B ⧸ (F.ideal ⊔ G.ideal)) →ₐ[k] R) : F.Solutions G R :=
  ⟨p.comp (Ideal.Quotient.mkₐ k _), (F.test G _).mpr (by
    intro x hx
    change p (Ideal.Quotient.mk _ x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])⟩

/-- The natural point correspondence of Theorem 12.9. -/
def points : F.Solutions G R ≃ ((B ⧸ (F.ideal ⊔ G.ideal)) →ₐ[k] R) where
  toFun p := Ideal.Quotient.liftₐ _ p.val ((F.test G _).mp p.property)
  invFun := F.readPoint G
  left_inv _ := Subtype.ext (AlgHom.ext fun _ => rfl)
  right_inv p := by
    apply AlgHom.ext
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl

/-- Postcomposition on quotient points is postcomposition on ambient data. -/
theorem points_natural (p : F.Solutions G R) (f : R →ₐ[k] S) :
    (F.readPoint G (f.comp (F.points G p))).val = f.comp p.val := by
  exact AlgHom.ext fun _ => rfl

/-- A single specified change of the ambient algebra tests both original
families at the composite point. -/
theorem test_change (f : B →ₐ[k] R) (p : R →ₐ[k] S) :
    (F.change f).ideal ⊔ (G.change f).ideal ≤ RingHom.ker p ↔
      F.laws.Holds (fun j x => p (f (F.data j x))) ∧
      G.laws.Holds (fun j x => p (f (G.data j x))) := by
  rw [F.ideal_change, G.ideal_change, sup_le_iff, Ideal.map_le_iff_le_comap,
    Ideal.map_le_iff_le_comap]
  exact and_congr (F.holds_iff (p.comp f)).symm (G.holds_iff (p.comp f)).symm

end SHIGURE.LawIntersection.Family
