import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainExtension

/-! # Scalar change of every comparison of tensor domain diagrams

## Implementation notes

For Theorem 22.2a(1) the action on the included submodules is determined by
the input maps. Transport the two positive preservation tests themselves
before applying Part 2's construction of a diagram map. Extending a partial
value to a total operation would require linear extensions that need not exist.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure

variable {R : Type u} [CommRing R] {σ : Signature.{u}}
  {A B C : Diagrams R σ}

/-- A Part 2 comparison sends every positive relation entry to its counterpart. -/
theorem sends (f : A ⟶ B) (r : σ.Rel) :
    (relTable A r).Sends (relTable B r) (inputMap (forgetHom f) (σ.relInputs r)) :=
  fun x hx => (readLinearArrow f).relation r ⟨x, hx⟩

/-- Both squares on a partial operation imply forward graph preservation. -/
theorem preserves (f : A ⟶ B) (p : σ.Partial) :
    (opTable A p).Preserves (opTable B p) (inputMap (forgetHom f) (σ.partialArity p).inputs)
      ((forgetHom f).onSort (σ.partialArity p).output) := by
  rintro x y ⟨hx, hy⟩
  exact ⟨(readLinearArrow f).domain p ⟨x, hx⟩, ((readLinearArrow f).value p ⟨x, hx⟩).symm.trans
    (congrArg ((forgetHom f).onSort (σ.partialArity p).output) hy)⟩

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Scalar transport in the input coordinates of a declaration is its tensor map. -/
private theorem input_transport {X Y : TensorStructure R σ} (f : X ⟶ Y) (Γ : List σ.SortType) :
    DomainTables.transport S (inputTensorBaseChange R X.carrier S Γ)
        (inputTensorBaseChange R Y.carrier S Γ) (inputMap f Γ) =
      inputMap (extendStructureMap S f) Γ :=
  TensorDomains.transport X.carrier Γ S f.onSort

/-- Even the image interpretation of relations preserves every membership square. -/
theorem change_sends (f : A ⟶ B) (r : σ.Rel) :
    (relation A.carrier (σ.relInputs r) S (relTable A r)).Sends
      (relation B.carrier (σ.relInputs r) S (relTable B r))
      (inputMap (extendStructureMap S (forgetHom f)) (σ.relInputs r)) := by
  have t := (sends f r).change S (inputTensorBaseChange R A.carrier S _)
    (inputTensorBaseChange R B.carrier S _)
  rw [input_transport] at t
  exact t

/-- Scalar change sends the whole partially defined graph to the target graph. -/
theorem change_preserves (a : Allows S A) (b : Allows S B) (f : A ⟶ B) (p : σ.Partial) :
    (operation A.carrier (σ.partialArity p).inputs S (opTable A p) (a p)).Preserves
      (operation B.carrier (σ.partialArity p).inputs S (opTable B p) (b p))
      (inputMap (extendStructureMap S (forgetHom f)) (σ.partialArity p).inputs)
      ((extendStructureMap S (forgetHom f)).onSort (σ.partialArity p).output) := by
  have t := (preserves f p).change S (inputTensorBaseChange R A.carrier S _)
    (LinearEquiv.refl S _) (a p) (inputTensorBaseChange R B.carrier S _)
    (LinearEquiv.refl S _) (b p)
  rw [input_transport] at t
  exact t

/-- Scalar extension of an arbitrary diagram arrow at this single permitted map. -/
def changeMap (a : Allows S A) (b : Allows S B) (f : A ⟶ B) :
    change S A a ⟶ change S B b :=
  homOfLinearMaps (extendStructureMap S (forgetHom f))
    (fun r x => change_sends S f r x.val x.property)
    (fun p x => (change_preserves S a b f p).sends x.val x.property)
    (fun p x => (change_preserves S a b f p).value x)

/-- Each recovered carrier map acts by scalar extension of the given linear map. -/
theorem changeMap_onSort (a : Allows S A) (b : Allows S B) (f : A ⟶ B) (s : σ.SortType) :
    ((changeMap S a b f).val s).hom = ((f.val s).hom).baseChange S := rfl

/-- Identity preservation on the whole submodule diagram. -/
theorem changeMap_id (a : Allows S A) : changeMap S a a (𝟙 A) = 𝟙 (change S A a) :=
  hom_ext fun _ => LinearMap.baseChange_id

/-- Composition in (22.1) commutes with changing the coefficient algebra. -/
theorem changeMap_comp (a : Allows S A) (b : Allows S B) (c : Allows S C)
    (f : A ⟶ B) (g : B ⟶ C) :
    changeMap S a c (f ≫ g) = changeMap S a b f ≫ changeMap S b c g :=
  hom_ext fun s => LinearMap.baseChange_comp (A := S) (f.val s).hom (g.val s).hom

/-- Equality after transport between two equal pairs of diagrams can be checked
on the carrier maps. -/
theorem map_heq {X Y X' Y' : Diagrams S σ} (f : X ⟶ Y) (g : X' ⟶ Y')
    (e : X = X') (d : Y = Y')
    (h : ∀ s, HEq ((f.val s).hom) ((g.val s).hom)) : HEq f g := by
  subst X' Y'
  exact heq_of_eq (hom_ext fun s => eq_of_heq (h s))

/-- At a universally permitted domain the comparison is the Part 2
arrow between the two original scalar extensions. -/
theorem changeMap_eq (a : A.AdmitsBaseChange) (b : B.AdmitsBaseChange) (f : A ⟶ B) :
    HEq (changeMap S (fun p => a p S) (fun p => b p S) f)
      (TensorDomainStructure.extendHom S a b f) :=
  map_heq S _ _ (change_eq S A a) (change_eq S B b) fun _ => HEq.rfl

end SHIGURE.Reconstruction.TensorDomains.Extension
