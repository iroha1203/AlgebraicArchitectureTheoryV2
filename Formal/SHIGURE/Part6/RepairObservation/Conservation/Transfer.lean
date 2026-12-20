import Formal.SHIGURE.Part4.Ariadne.CompareAllCriterion
import Formal.SHIGURE.Part4.Ariadne.FiberActualData

/-! # Transporting the full repair output under Theorem 11.22

## Implementation notes

A target together with its requested comparison is an endpoint fiber
of Construction 8.8. Equivalence is characterized by the existence
of such lifts and the unique triangle between any two of them.
This keeps all identifications with the target, even when they have
the same underlying correction.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory ConstrainedChanges HomologicalComplex
universe u
variable {A B : Type*} [Category* A] [Category* B] (P : A ⥤ B)

/-- A comparison which is an equivalence lifts every specified target. -/
theorem lifts [P.IsEquivalence] (k : B) : Nonempty (EndpointFiber P k) :=
  ⟨endpointFiberObj P k (P.objPreimage k) (P.objObjPreimageIso k)⟩

/-- Full faithfulness gives a unique triangle between any two lifts. -/
theorem unique_triangle [P.Full] [P.Faithful] (k : B) (x y : EndpointFiber P k) :
    ∃! _ : x ⟶ y, True := by
  let f := P.preimage (x.iso.hom ≫ y.iso.inv)
  have e : P.map f ≫ y.iso.hom = x.iso.hom := by
    dsimp only [f]
    rw [P.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨endpointFiberHom P k f e, trivial, fun g _ => ?_⟩
  refine Limits.CategoricalPullback.hom_ext ?_ (Subsingleton.elim _ _)
  apply P.map_injective
  apply (cancel_mono y.iso.hom).mp
  exact (endpointFiber_hom_condition P k g).trans e.symm

/-- Recover the preimage of an isomorphism by the triangle to its target. -/
theorem preimage_unique (a b : A) (i : P.obj a ≅ P.obj b)
    (h : ∀ x y : EndpointFiber P (P.obj b), ∃! _ : x ⟶ y, True) :
    ∃! f : a ⟶ b, P.map f = i.hom := by
  let x := endpointFiberObj P (P.obj b) a i
  let y := endpointFiberObj P (P.obj b) b (Iso.refl _)
  obtain ⟨f, _, unique⟩ := h x y
  have e : P.map f.fst ≫ 𝟙 (P.obj b) = i.hom := endpointFiber_hom_condition P (P.obj b) f
  refine ⟨f.fst, (Category.comp_id _).symm.trans e, fun g hg => ?_⟩
  let v : x ⟶ y := endpointFiberHom P (P.obj b) g ((Category.comp_id _).trans hg)
  exact congrArg (fun u : x ⟶ y => u.fst) (unique v trivial)

section Groupoid
variable {D : Type*} [Groupoid D] (Q : A ⥤ D)

/-- For a groupoid target every arrow is an isomorphism. The endpoint
conditions therefore recover full faithfulness on all arrows. -/
theorem equivalence_iff :
    Q.IsEquivalence ↔ ∀ k : D, Nonempty (EndpointFiber Q k) ∧
      ∀ x y : EndpointFiber Q k, ∃! _ : x ⟶ y, True := by
  constructor
  · intro h
    letI := h
    exact fun k => ⟨lifts Q k, unique_triangle Q k⟩
  · intro h
    have unique {a b : A} (f : Q.obj a ⟶ Q.obj b) : ∃! u : a ⟶ b, Q.map u = f :=
      preimage_unique Q a b (asIso f) (h (Q.obj b)).2
    exact {
      full := ⟨fun {_ _} f => (unique f).exists⟩
      faithful := ⟨fun {a b f g} e => (unique (Q.map g)).unique e rfl⟩
      essSurj := ⟨fun k => by
        obtain ⟨x⟩ := (h k).1
        exact ⟨x.fst, ⟨x.iso⟩⟩⟩ }

end Groupoid

variable {C D : CochainComplex Ab.{u} ℕ} (F : C ⟶ D)

/-- Section 21.9. The three low-degree conditions of Theorem 11.22
are exactly the conditions for every specified output to lift uniquely
up to a unique compatible reidentification, over all closed defects. -/
theorem all_targets :
    (∀ δ : C.X 2, C.d 2 3 δ = 0 → ∀ k : Recovery.Object D (F.f 2 δ),
      Nonempty (Recovery.Fiber F k) ∧ ∀ x y : Recovery.Fiber F k, ∃! _ : x ⟶ y, True) ↔
      IsIso (homologyMap F 0) ∧ IsIso (homologyMap F 1) ∧ Mono (homologyMap F 2) := by
  rw [← Recovery.criterion]
  exact forall_congr' fun δ => forall_congr' fun _ => (equivalence_iff (Recovery.compare F δ)).symm

end SHIGURE.Ariadne.Conservation.Target
