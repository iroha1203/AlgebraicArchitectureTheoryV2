import Formal.SHIGURE.Part2.Quotient.BasedRealizationGeometry

/-!
# Actual based-point isomorphism detection

Section 6.4's coefficient points agree precisely when the original
based realizations admit an actual marking-preserving isomorphism.

## Implementation notes

The proof uses the existing all-scheme marking classifier and its
isomorphism-class quotient. The underlying realization isomorphism and
its basis-preservation equations are retained as public APIs.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped CategoryTheory.MonObj

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The actual based-point classifier retains the marking isomorphism class of the original bases. -/
theorem basedPoint_markClass {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b) :
    Marked.markedSchemePointEquiv P rank rank T b (basedPoint P rank E) =
      Marked.markClass P rank rank (basedMarkedRealization P rank E) := by
  unfold basedPoint
  exact (Marked.markedSchemePointEquiv P rank rank T b).apply_symm_apply _

/-- Equality of coefficient points is precisely existence of an actual marking-preserving isomorphism. -/
theorem basedPoint_eq_iff_nonempty_markedIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E F : Marked.SchemeBasedRealization P rank b) :
    basedPoint P rank E = basedPoint P rank F ↔
      Nonempty (basedMarkedRealization P rank E ≅ basedMarkedRealization P rank F) := by
  constructor
  · intro h
    have hm := congrArg (Marked.markedSchemePointEquiv P rank rank T b) h
    rw [basedPoint_markClass, basedPoint_markClass] at hm
    let Q := Quotient (isIsomorphicSetoid (Marked.SchemeMarkedRealization P rank rank b))
    have hq : (Quotient.mk _ (basedMarkedRealization P rank E) : Q) =
        Quotient.mk _ (basedMarkedRealization P rank F) :=
      (equivShrink Q).injective hm
    exact Quotient.exact hq
  · rintro ⟨i⟩
    exact basedPoint_eq_of_markedIso P rank E F i

/-- Actual underlying realization isomorphisms preserving the selected bases lift to the original marked category. -/
def basedMarkedIsoOfRealizationIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E F : Marked.SchemeBasedRealization P rank b) (e : E.realization ≅ F.realization)
    (h : ∀ s, (E.basis s).hom ≫ e.hom.hom.onSort s = (F.basis s).hom) :
    basedMarkedRealization P rank E ≅ basedMarkedRealization P rank F where
  hom := ObjectProperty.homMk { realization := e.hom, preserves := h }
  inv := ObjectProperty.homMk
    { realization := e.inv
      preserves := fun s => by
        have hi := congrArg (fun m : E.realization ⟶ E.realization => m.hom.onSort s) e.hom_inv_id
        change e.hom.hom.onSort s ≫ e.inv.hom.onSort s = 𝟙 _ at hi
        change (F.basis s).hom ≫ e.inv.hom.onSort s = (E.basis s).hom
        rw [← h s, Category.assoc, hi, Category.comp_id] }
  hom_inv_id := ObjectProperty.hom_ext _ (Marked.SchemeMarkedData.Hom.ext e.hom_inv_id)
  inv_hom_id := ObjectProperty.hom_ext _ (Marked.SchemeMarkedData.Hom.ext e.inv_hom_id)

/-- Forgetting markings retains the actual original realization isomorphism. -/
def basedMarkedIsoRealization {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E F : Marked.SchemeBasedRealization P rank b)
    (e : basedMarkedRealization P rank E ≅ basedMarkedRealization P rank F) :
    E.realization ≅ F.realization where
  hom := e.hom.hom.realization
  inv := e.inv.hom.realization
  hom_inv_id := congrArg (fun m => m.hom.realization) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.hom.realization) e.inv_hom_id

omit [Finite sig.SortType] in
/-- The original marked isomorphism's actual realization map preserves each selected basis. -/
theorem basedMarkedIsoRealization_preserves {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E F : Marked.SchemeBasedRealization P rank b)
    (e : basedMarkedRealization P rank E ≅ basedMarkedRealization P rank F) (s) :
    (E.basis s).hom ≫ (basedMarkedIsoRealization P rank E F e).hom.hom.onSort s =
      (F.basis s).hom := e.hom.hom.preserves s

end
end SHIGURE.RealizationFamilies.Quotient
