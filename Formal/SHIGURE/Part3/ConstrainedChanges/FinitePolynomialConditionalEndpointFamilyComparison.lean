import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-!
# Lifting the actual comparison between two fixed-endpoint functors

## Implementation notes

Use the pullback cone at the actual fixed endpoint and rebase along its specified comparison.
This keeps the original diagram projection. Replacing the endpoint with an equal chosen object
alone would omit the conjugation of the fixed identification.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {C D M : Type*} [Category C] [Category D] [Category M]
  (H : D ⥤ M) {a b : M}

/-- Move only the fixed realization along its specified comparison, keeping
the same whole original record and its chosen identification. -/
def endpointFiberRebase (δ : a ≅ b) : EndpointFiber H a ⥤ EndpointFiber H b where
  obj x := ⟨x.fst, x.snd, x.iso ≪≫ δ⟩
  map f := endpointFiberHom H b f.fst (by
    have original := endpointFiber_hom_condition H a f
    change H.map f.fst ≫ (_ ≫ δ.hom) = _ ≫ δ.hom
    rw [← Category.assoc, original])
  map_id := by
    intro x
    apply CategoricalPullback.hom_ext
    · rfl
    · apply Subsingleton.elim
  map_comp := by
    intro x y z f g
    apply CategoricalPullback.hom_ext
    · rfl
    · apply Subsingleton.elim

/-- A natural comparison of the underlying records lifts to endpoint
fibers once the actual external identifications satisfy the fixed-target
square. Naturality retains every original comparison arrow. -/
def endpointFiberComparisonIso
    (F : C ⥤ EndpointFiber H a) (G : C ⥤ EndpointFiber H b) (δ : a ≅ b)
    (κ : F ⋙ CategoricalPullback.π₁ _ _ ≅ G ⋙ CategoricalPullback.π₁ _ _)
    (square : ∀ x, H.map (κ.app x).hom ≫ (G.obj x).iso.hom = (F.obj x).iso.hom ≫ δ.hom) :
    F ⋙ endpointFiberRebase H δ ≅ G :=
  NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (κ.app x) (eqToIso (Subsingleton.elim _ _)) (by
      simpa [endpointFiberRebase] using square x))
    (fun f => by
      apply CategoricalPullback.hom_ext
      · exact κ.hom.naturality f
      · apply Subsingleton.elim)

end SHIGURE.ConstrainedChanges
