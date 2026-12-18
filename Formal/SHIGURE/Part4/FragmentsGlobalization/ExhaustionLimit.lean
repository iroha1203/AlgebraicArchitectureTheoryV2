import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionComparison
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRaised

/-! # The comparison is an isomorphism by degreewise recovery in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{v} R) ℤ}
  {D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ} (r : ∀ n, D (n+1) ⟶ D n)
  (p : ∀ n, C ⟶ D n) (h : ∀ n, p (n+1) ≫ r n = p n)
  (hv : ∀ b, Recovers (C.X b) (fun n => (D n).X b)
    (fun n => (r n).f b) (fun n => (p n).f b))

include hv in
/-- Injectivity and surjectivity follow from uniqueness and existence
for all compatible families in the indicated degree. -/
theorem collect_bijective (b : ℤ) : Function.Bijective (collect r p h b) := by
  have ex (x : (degreeTower D r b).L) : ∃! y, ∀ n, (p n).f b y = x.val n :=
    hv b x.val ((mem_limit_iff (M := fun n => (degreeTower D r b).obj n)
      (degreeTower D r b).step _).mp x.property)
  constructor
  · intro x y e
    apply (ex (collect r p h b y)).unique
    · exact fun n => congrFun (congrArg Subtype.val e) n
    · exact fun _ => rfl
  · intro x
    obtain ⟨y,e,_⟩ := ex x
    exact ⟨y,Subtype.ext (funext e)⟩

/-- The canonical comparison is an isomorphism of complexes. -/
def limitIso : C ≅ limitComplex D r :=
  HomologicalComplex.Hom.isoOfComponents
    (fun b => (LinearEquiv.ofBijective _ (collect_bijective r p h hv b)).toModuleIso)
    (fun i j _ => (comparison r p h).comm i j)

/-- The forward map is the same canonical comparison. -/
theorem limitIso_hom : (limitIso r p h hv).hom = comparison r p h := by
  apply HomologicalComplex.Hom.ext
  funext b
  rfl

end SHIGURE.Exhaustion
