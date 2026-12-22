import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory

/-! # Transport of fixed fibers over renamed carriers (Theorem 23.2)

Apply the isomorphisms produced by the carrier and slot transport both
to the candidates and to the given fixed objects. The chosen gluing
isomorphisms are transported as data. This gives an explicit bijection
of the full Hom sets of Construction 8.8 and Definition 8.11. The formulas
work for arbitrary intermediate diagram arrows.

## Implementation notes

Construction 8.8 and Definition 8.11 use a specified identification. Conjugating that
identification at both ends gives the correct formula for transporting its triangle.
Replacing each endpoint by its isomorphism class would discard the triangle and its
automorphisms.
-/

universe u v w z r s t l

namespace SHIGURE.FiniteDetermination.Search.Alias

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SemanticChanges

variable {C : Type u} [Category.{v} C] {M : Type w} [Category.{z} M]
variable {J : Type r} [Category.{s} J] {K : Type t} [Category.{l} K]

/-- Move a whole diagram along specified independent renamings of its vertices. -/
def diagram (D : J ⥤ C) (Y : J → C) (e : ∀ j, D.obj j ≅ Y j) : J ⥤ C where
  obj := Y
  map {i j} f := (e i).homCongr (e j) (D.map f)
  map_id j := by rw [D.map_id, Iso.homCongr_apply, Category.id_comp, Iso.inv_hom_id]
  map_comp {i j k} f g := by
    rw [D.map_comp]
    exact Iso.homCongr_comp (e i) (e j) (e k) _ _

/-- The renamed assignments on all arrows form an actual natural isomorphism. -/
def diagramIso (D : J ⥤ C) (Y : J → C) (e : ∀ j, D.obj j ≅ Y j) :
    D ≅ diagram D Y e :=
  NatIso.ofComponents e (by
    intro i j f
    change D.map f ≫ (e j).hom = (e i).hom ≫ (e i).homCongr (e j) (D.map f)
    rw [Iso.homCongr_apply, Iso.hom_inv_id_assoc])

variable (F : C ⥤ M) {a b : M} (u : a ≅ b)

/-- Move both the candidate object and the designated fixed endpoint.
The old identification is conjugated by the two given isomorphisms. -/
def endpoint (x : EndpointFiber F a) {X : C} (e : x.fst ≅ X) : EndpointFiber F b :=
  endpointFiberObj F b X ((F.mapIso e).isoCongr u x.iso)

variable (x y : EndpointFiber F a) {X Y : C} (e : x.fst ≅ X) (f : y.fst ≅ Y)

/-- The original fixed equation and its renamed version are equivalent. -/
theorem endpoint_iff (p : x.fst ⟶ y.fst) :
    F.map (e.homCongr f p) ≫ (endpoint F u y f).iso.hom = (endpoint F u x e).iso.hom ↔
      F.map p ≫ y.iso.hom = x.iso.hom := by
  rw [Iso.homCongr_apply, F.map_comp, F.map_comp]
  exact fixed_iff (F.mapIso e) (F.mapIso f) u (F.map p) y.iso.hom x.iso.hom

/-- Transport and inverse transport between all arrows of the two actual fibers. -/
def endpointHom :
    (x ⟶ y) ≃ (endpoint F u x e ⟶ endpoint F u y f) where
  toFun p := endpointFiberHom F b (e.homCongr f p.fst)
    ((endpoint_iff F u x y e f p.fst).mpr (endpointFiber_hom_condition F a p))
  invFun p := endpointFiberHom F a ((e.homCongr f).symm p.fst) (by
    rw [← endpoint_iff F u x y e f, Equiv.apply_symm_apply]
    exact endpointFiber_hom_condition F b p)
  left_inv p := CategoricalPullback.hom_ext ((e.homCongr f).symm_apply_apply p.fst)
    (Subsingleton.elim _ _)
  right_inv p := CategoricalPullback.hom_ext ((e.homCongr f).apply_symm_apply p.fst)
    (Subsingleton.elim _ _)

/-- The Hom equivalence preserves identity arrows even in a nontrivial fixed fiber. -/
theorem endpoint_id : endpointHom F u x x e e (𝟙 x) = 𝟙 (endpoint F u x e) := by
  apply CategoricalPullback.hom_ext _ (Subsingleton.elim _ _)
  change e.homCongr e (𝟙 x.fst) = 𝟙 X
  rw [Iso.homCongr_apply, Category.id_comp, Iso.inv_hom_id]

/-- Composition between any three chosen representatives is exactly transported composition. -/
theorem endpoint_comp (z : EndpointFiber F a) {Z : C} (g : z.fst ≅ Z)
    (p : x ⟶ y) (q : y ⟶ z) :
    endpointHom F u x z e g (p ≫ q) =
      endpointHom F u x y e f p ≫ endpointHom F u y z f g q :=
  CategoricalPullback.hom_ext (Iso.homCongr_comp e f g p.fst q.fst) (Subsingleton.elim _ _)

/-- Simultaneous source and target renamings give the actual Chapter 7 comparison. -/
def changeIso {A B A' B' : C} (g : A ⟶ B) (i : A ≅ A') (j : B ≅ B') :
    change C g ≅ change C (i.homCongr j g) :=
  Core.isoMk (Arrow.isoMk' g _ i j (by rw [Iso.homCongr_apply, Iso.hom_inv_id_assoc]))

section Native

variable {S T : Theory.{u}} {d d' : Inventory S} {c c' : Inventory T}
variable (i : Alias d.frame d'.frame) (j : Alias c.frame c'.frame)
variable (p : d.Lawful) (q : c.Lawful)

/-- In particular the sortwise table renaming induces the specified native change isomorphism. -/
noncomputable def nativeChange (g : d.endpoint p ⟶ c.endpoint q) :
    change TotalModel g ≅ change TotalModel (Inventory.renamedHom i j p q g) :=
  changeIso g (Inventory.renameEndpoint i p) (Inventory.renameEndpoint j q)

end Native

section Completion

variable {ι : K ⥤ J} {A B : K ⥤ C} (b : A ≅ B)
variable (p q : DiagramCompletion ι A) {P Q : J ⥤ C}
variable (i : p.fst.of ≅ P) (j : q.fst.of ≅ Q)

/-- Transport an actual completion, including its entire fixed natural identification.
The two input natural isomorphisms may be formed by `diagramIso` above. -/
def completion (b : A ≅ B) (p : DiagramCompletion ι A) {P : J ⥤ C}
    (i : p.fst.of ≅ P) : DiagramCompletion ι B :=
  endpoint (diagramRestriction ι) (Core.isoMk b) p (Core.isoMk i)

/-- On fixed diagrams transport is conjugation by the restricted natural comparison
and the specified renaming of the given fixed diagram. -/
theorem completion_identification :
    fixedIdentification ι B (completion b p i) =
      (CategoryTheory.Functor.isoWhiskerLeft ι i).isoCongr b (fixedIdentification ι A p) := by
  apply Iso.ext
  apply NatTrans.ext
  funext a
  rfl

/-- All the actual comparisons of Definition 8.11 are recovered in both directions. -/
def completionHom :
    (p ⟶ q) ≃ (completion b p i ⟶ completion b q j) :=
  endpointHom (diagramRestriction ι) (Core.isoMk b) p q (Core.isoMk i) (Core.isoMk j)

/-- Every component of the transported comparison is the prescribed conjugate. -/
theorem completion_component (f : p ⟶ q) (a : J) :
    ((completionHom b p q i j f).fst.iso.app a).hom =
      (i.app a).homCongr (j.app a) (f.fst.iso.app a).hom := rfl

end Completion

end SHIGURE.FiniteDetermination.Search.Alias
