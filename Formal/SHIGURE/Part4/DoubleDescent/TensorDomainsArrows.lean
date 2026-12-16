import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsObjects
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsUnary
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsPrimitiveMaps

/-! # Recover the original linear maps from a presentation morphism -/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}} {A B : Model X sig}

/-- Once the map on the auxiliary ambient sort is fixed by its frame,
the embedding square is equivalent to the original factorization. -/
theorem domain_square (d : Slot sig) (a : domain A.obj d ⟶ domain B.obj d)
    (b : ambient A.obj d ⟶ ambient B.obj d)
    (m : tensorModules (carrier A.obj) (inputs sig d) ⟶
      tensorModules (carrier B.obj) (inputs sig d))
    (h : frame A.obj d ≫ b = m ≫ frame B.obj d) :
    embed A.obj d ≫ b = a ≫ embed B.obj d ↔ a ≫ inclusion B d = inclusion A d ≫ m := by
  letI := (B.property d).1
  rw [← inclusion_to_ambient, ← inclusion_to_ambient, Category.assoc, h,
    ← Category.assoc, ← Category.assoc, cancel_mono]
  exact eq_comm

/-- Read off the maps on original sorts and the maps induced on all
specified relations and domains. -/
def read (g : A ⟶ B) : LinearArrow A B where
  base := originalMap g.hom
  onDomain d := g.hom.hom.onSort (Sum.inr (Sum.inr d))
  comm d := by
    let f := g.hom.hom.onSort
    exact (domain_square (A := A) (B := B) d (f (.inr (.inr d))) (f (.inr (.inl d)))
      _ ((frame_iff (A := A.obj) (B := B.obj) f d).mp
        (g.hom.hom.preservesTotal (Sum.inr (Sum.inl d))))).mp
      ((embed_iff (A := A.obj) (B := B.obj) f d).mp
        (g.hom.hom.preservesTotal (Sum.inr (Sum.inr (Sum.inl d)))))
  preserves p := ((value_iff (A := A.obj) (B := B.obj) g.hom.hom.onSort p).mp
    (g.hom.hom.preservesTotal (Sum.inr (Sum.inr (Sum.inr p))))).symm

/-- The auxiliary sort maps are uniquely determined by the original
structure map, without assuming any of its components invertible. -/
theorem read_injective : Function.Injective (read (A := A) (B := B)) := by
  intro g h e
  have base (s : sig.SortType) : g.hom.hom.onSort (Sum.inl s) = h.hom.hom.onSort (Sum.inl s) :=
    congrArg (fun k => k.base.hom.onSort s) e
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  rintro (s | (d | d))
  · exact base s
  · letI := (A.property d).1
    apply (cancel_epi (frame A.obj d)).mp
    rw [(frame_iff (A := A.obj) (B := B.obj) g.hom.hom.onSort d).mp
          (g.hom.hom.preservesTotal (Sum.inr (Sum.inl d))),
        (frame_iff (A := A.obj) (B := B.obj) h.hom.hom.onSort d).mp
          (h.hom.hom.preservesTotal (Sum.inr (Sum.inl d))), funext base]
  · exact congrArg (fun k => k.onDomain d) e

end SHIGURE.TensorDomains
