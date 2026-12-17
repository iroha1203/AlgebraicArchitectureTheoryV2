import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerSequence

/-! # Restriction of additive characters in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} {S T : Set L.Candidate} (i : S ⊆ T) (H : Frame K R)

/-- Integer-linear forms in the prescribed subgroup are precisely additive characters. -/
def integerCharacters (d : ℕ) (A : Type*) [AddCommGroup A] :
    (A →ₗ[ℤ] fractions d) ≃+ Characters d A :=
  (addMonoidHomLequivInt ℤ).symm.toAddEquiv

/-- The left arrow with codomain the additive character group of the actual cohomology. -/
def intoCharacters (d : ℕ) : integralLoss L i R d →+ Characters d (L.H1 T H) :=
  (integerCharacters d _).toAddMonoidHom.comp (integralInto L i H d).toAddMonoidHom

variable {d : ℕ} (a : ∀ x (z : R.A x), d • z = 0)

include a in
/-- The short exact sequence in Theorem 11.23, using restriction of additive characters. -/
theorem restriction_exact :
    Function.Injective (intoCharacters L i H d) ∧
    Function.Exact (intoCharacters L i H d) (restrictChar d (L.incH1 H i)) ∧
    Function.Surjective (restrictChar d (L.incH1 H i)) := by
  obtain ⟨hi,he,_⟩ := integral_sequence L i H a
  refine ⟨(integerCharacters d _).injective.comp hi, ?_,
    fun χ => extend _ (incH1_injective L H i) (class_exponent L H a T) χ⟩
  intro u
  constructor
  · intro hu
    obtain ⟨v,hv⟩ := (he u.toIntLinearMap).mp (LinearMap.ext fun x => DFunLike.congr_fun hu x)
    exact ⟨v, AddMonoidHom.ext fun x => DFunLike.congr_fun hv x⟩
  · rintro ⟨v,rfl⟩
    exact AddMonoidHom.ext fun x => DFunLike.congr_fun ((he _).mpr ⟨v,rfl⟩) x

end SHIGURE.Ariadne.Freeze
