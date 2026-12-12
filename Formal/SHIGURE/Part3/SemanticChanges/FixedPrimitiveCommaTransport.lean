import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaEndpointFiber

/-! # Fixed-interpretation comparisons under a change of the two endpoint models

## Implementation notes

Theorem 7.6 uses the actual pullback cell on all native arrows. The mathlib
comma map applies it after transporting the state. Using the comma map before
reading the primitive maps back retains both independent endpoint isomorphisms
and their square, including comparisons between distinct endpoint models.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.FixedPrimitiveChange

open CategoryTheory

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
  {F : D ⥤ C} {G : D' ⥤ C'}
  {State : C → D → Type*} {State' : C' → D' → Type*}
  (read : ∀ A B, State A B ≃ (A ⟶ F.obj B))
  (read' : ∀ A B, State' A B ≃ (A ⟶ G.obj B))
  (L : C ⥤ C') (R : D ⥤ D') (χ : F ⋙ L ≅ R ⋙ G)

/-- Theorem 7.6. The two given changes of model and their pullback comparison
carry all native comma squares to the new fixed interpretation. -/
def nativeTransport : Core (NativeComma F) ⥤ Core (NativeComma G) :=
  (Comma.map (L := 𝟭 C) (L' := 𝟭 C') (R := F) (R' := G) (F₁ := L) (F₂ := R) (F := L)
    ((Functor.rightUnitor L).hom ≫ (Functor.leftUnitor L).inv) χ.hom).core

/-- Theorem 7.6. The transported state uses the original map followed by the
actual comparison, on arbitrary independent models. -/
theorem nativeTransport_hom (X : Core (NativeComma F)) :
    ((nativeTransport L R χ).obj X).of.hom = L.map X.of.hom ≫ χ.hom.app X.of.right := by
  change (𝟙 (L.obj X.of.left) ≫ 𝟙 _) ≫ L.map X.of.hom ≫ χ.hom.app X.of.right = _
  rw [Category.id_comp, Category.id_comp]

/-- Both endpoint isomorphisms of the transported comparison are the given
model changes applied to the original comparison of Theorem 7.6. -/
theorem nativeTransport_comparison {X Y : Core (NativeComma F)} (g : X ⟶ Y) :
    Comma.leftIso ((nativeTransport L R χ).map g).iso = L.mapIso (Comma.leftIso g.iso) ∧
    Comma.rightIso ((nativeTransport L R χ).map g).iso = R.mapIso (Comma.rightIso g.iso) := by
  constructor <;> apply Iso.ext <;> rfl

/-- Conjugate the native action by the two presentation equivalences.
Theorem 7.6 allows distinct presentations at the two ends. -/
def presentTransport {A A' B B' : Type*}
    [Category* A] [Category* A'] [Category* B] [Category* B']
    (E : A ≌ B) (E' : A' ≌ B') (L : B ⥤ B') : A ⥤ A' :=
  (E.functor ⋙ L) ⋙ E'.inverse

/-- The counit compares both routes on all morphisms, also for the
literal set-valued and locally free presentations of Theorem 7.6. -/
def presentTransportEvaluation {A A' B B' : Type*}
    [Category* A] [Category* A'] [Category* B] [Category* B']
    (E : A ≌ B) (E' : A' ≌ B') (L : B ⥤ B') :
    presentTransport E E' L ⋙ E'.functor ≅ E.functor ⋙ L :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ E'.counitIso ≪≫ Functor.rightUnitor _

/-- Theorem 7.6. Read the transported native square back into the original
primitive vocabulary using the two model-map equivalences. -/
def transport : ComparisonGroupoid read ⥤ ComparisonGroupoid read' :=
  presentTransport (comparisonEquivalence read) (comparisonEquivalence read') (nativeTransport L R χ)

/-- Theorem 7.6. The actual primitive state read after transport is the native
action on the original state followed by the pullback cell. -/
theorem transport_state (X : ComparisonGroupoid read) :
    read' (L.obj X.source) (R.obj X.target) ((transport read read' L R χ).obj X).state =
      L.map (read X.source X.target X.state) ≫ χ.hom.app X.target := by
  exact ((read' (L.obj X.source) (R.obj X.target)).apply_symm_apply
      (((nativeTransport L R χ).obj (objectEquiv read X)).of.hom)).trans
    (nativeTransport_hom L R χ (objectEquiv read X))

/-- Theorem 7.6. The comparison of evaluation routes is natural in all
primitive squares, by the counit of the target comparison equivalence. -/
def transportEvaluation :
    transport read read' L R χ ⋙ (comparisonEquivalence read').functor ≅
      (comparisonEquivalence read).functor ⋙ nativeTransport L R χ :=
  presentTransportEvaluation (comparisonEquivalence read) (comparisonEquivalence read')
    (nativeTransport L R χ)

/-- At strict endpoints the whole Hom is transported by the same cell
as the native comma action of Theorem 7.6. -/
def strictTransport {A : C} {B : D} (P : StrictEndpointFiber read A B) :
    StrictEndpointFiber read' (L.obj A) (R.obj B) :=
  strictEndpointObject read' (L.map (strictEndpointHom read P) ≫ χ.hom.app B)

/-- Recover the actual transported Hom between the new fixed endpoints. -/
theorem strictTransport_read {A : C} {B : D} (P : StrictEndpointFiber read A B) :
    strictEndpointHom read' (strictTransport read read' L R χ P) =
      L.map (strictEndpointHom read P) ≫ χ.hom.app B :=
  strictEndpointHom_strictEndpointObject read' _

end SHIGURE.SemanticChanges.FixedPrimitiveChange
