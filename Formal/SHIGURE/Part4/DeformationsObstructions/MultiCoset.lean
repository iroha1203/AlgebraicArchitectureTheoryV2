import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDifference

/-! # The full coset of possible triple classes in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v w : Tangent S)

/-- The indeterminacy is the sum of the three subspaces over k. -/
def ambiguity : Submodule k (Obstruction S) :=
  LinearMap.range (mixed S u) ⊔ LinearMap.range (mixed S v) ⊔ LinearMap.range (mixed S w)

/-- The actual set of attainable classes, without choosing a base correction. -/
def attainable : Set (Obstruction S) :=
  Set.range (fun c : Corrections S u v w => classOf S c.residual)

/-- The three arguments in the indeterminacy can vary independently. -/
theorem mem_ambiguity (r : Obstruction S) :
    r ∈ ambiguity S u v w ↔
      ∃ a b d, mixed S u d + mixed S v b + mixed S w a = r := by
  rw [ambiguity,Submodule.mem_sup]
  constructor
  · rintro ⟨q,hq,_,⟨a,rfl⟩,rfl⟩
    obtain ⟨_,⟨d,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    exact ⟨a,b,d,rfl⟩
  · rintro ⟨a,b,d,rfl⟩
    exact ⟨_,Submodule.mem_sup.mpr ⟨_,⟨d,rfl⟩,_,⟨b,rfl⟩,rfl⟩,_,⟨a,rfl⟩,rfl⟩

/-- The set of all choices is the full translate of the indeterminacy
by the class associated with any one choice. -/
theorem coset (c : Corrections S u v w) :
    attainable S u v w =
      (fun x => classOf S c.residual + x) '' (ambiguity S u v w : Set (Obstruction S)) := by
  ext r
  constructor
  · rintro ⟨c',rfl⟩
    obtain ⟨a,b,d,rfl⟩ := c.shift_onto c'
    exact ⟨_,(mem_ambiguity S u v w _).mpr ⟨a,b,d,rfl⟩,(c.shift_class a b d).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,b,d,rfl⟩ := (mem_ambiguity S u v w x).mp hx
    exact ⟨_,c.shift_class a b d⟩

end SHIGURE.Mixed
