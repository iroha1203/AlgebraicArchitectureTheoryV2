import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolSections

/-! # Gluing solutions on any ringed site in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Opposite Alternating
namespace Sections
variable {C : Type u} [Category.{v} C]

variable {O : Cᵒᵖ ⥤ CommRingCat.{max u v}} (a : Datum O)

/-- Glue all coordinates in the structure sheaf. Separatedness then
detects both the equations and equality of the resulting sequences. -/
theorem isSheaf (J : GrothendieckTopology C) (h : Presheaf.IsSheaf J O) :
    Presheaf.IsSheaf J (sections a) := by
  have hs := (Presheaf.isSheaf_iff_isSheaf_forget J O (forget CommRingCat)).mp h
  have he := (isSheaf_iff_isSheaf_of_type J _).mp hs
  apply (isSheaf_iff_isSheaf_of_type J _).mpr
  intro X S hS x hx
  let xs (n : ℕ) : Presieve.FamilyOfElements (O ⋙ forget CommRingCat) S :=
    fun _ f hf => (x f hf).val n
  have compatible (n : ℕ) : (xs n).Compatible := by
    intro Y Z W p q i j hi hj e
    exact congrArg (fun y : Fiber a (op W) => y.val n) (hx p q hi hj e)
  choose c hc using fun n => (he S hS (xs n) (compatible n)).exists
  have eq : diff (O.obj (op X)) c = a.seq (op X) := by
    funext n
    apply (he S hS).isSeparatedFor.ext
    intro Y f hf
    change (O.map f.op).hom (diff _ c n) = (O.map f.op).hom (a.seq _ n)
    rw [← map_diff]
    have e : (fun k => (O.map f.op).hom (c k)) = (x f hf).val :=
      funext fun k => hc k f hf
    rw [e,(x f hf).property]
    exact (a.natural f.op n).symm
  refine ⟨⟨c,eq⟩,?_,?_⟩
  · intro Y f hf
    exact Subtype.ext (funext fun n => hc n f hf)
  · intro y hy
    apply Subtype.ext
    funext n
    exact (he S hS (xs n) (compatible n)).unique
      (fun Y f hf => congrArg (fun z : Fiber a (op Y) => z.val n) (hy f hf)) (hc n)

end Sections

end SHIGURE.Protocol
