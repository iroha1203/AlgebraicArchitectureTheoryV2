import Formal.SHIGURE.Part2.Schemes.AffineSubmoduleGluing

/-! # Natural comparisons between affine submodule gluings

Affine inclusions induce maps of the actual glued submodule sheaves.
Equality of the affine submodules gives inverse maps over their common
ambient, and monomorphism cancellation proves the resulting native isomorphism.

## Implementation notes

The module maps preserve the underlying ambient section. Their construction
uses section submodule inclusions; it does not transport whole module objects
along an equality. The inverse equations are proved for arbitrary category
objects and monomorphisms before specialization to the glued modules.
-/

namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
noncomputable section
universe u

/-- Two maps between subobjects of the same ambient object are inverse isomorphisms when both
commute with their monic inclusions. -/
private def isoOfMapsOverMonos {K : Type*} [Category* K] {A B C : K}
    (i : A ⟶ C) (j : B ⟶ C) [Mono i] [Mono j]
    (f : A ⟶ B) (g : B ⟶ A) (hf : f ≫ j = i) (hg : g ≫ i = j) : A ≅ B where
  hom := f
  inv := g
  hom_inv_id := by
    apply (cancel_mono i).1
    calc
      (f ≫ g) ≫ i = f ≫ (g ≫ i) := Category.assoc _ _ _
      _ = f ≫ j := congrArg (f ≫ ·) hg
      _ = i := hf
      _ = (𝟙 A) ≫ i := (Category.id_comp i).symm
  inv_hom_id := by
    apply (cancel_mono j).1
    calc
      (g ≫ f) ≫ j = g ≫ (f ≫ j) := Category.assoc _ _ _
      _ = g ≫ i := congrArg (g ≫ ·) hf
      _ = j := hg
      _ = (𝟙 B) ≫ j := (Category.id_comp j).symm

namespace AffineSubmoduleData
variable {X : Scheme.{u}} {C : X.Modules} (D E : AffineSubmoduleData C)
    (qc : IsQuasiCoherentModule C)

/-- The affine inclusions preserve membership on every open. This is the
section-level comparison API for the original affine gluing construction. -/
theorem sections_le (h : ∀ U, D.submodule U ≤ E.submodule U) (W : X.Opens) :
    D.sections W ≤ E.sections W := by
  intro x hx V inside
  exact h V (hx V inside)

/-- The native module map induced by the original affine submodule inclusions. -/
def mapOfLE (h : ∀ U, D.submodule U ≤ E.submodule U) : D.module qc ⟶ E.module qc :=
  ⟨{ app W := ModuleCat.ofHom (Submodule.inclusion (D.sections_le E h W.unop))
     naturality _ := by ext x; apply Subtype.ext; rfl }⟩

/-- The comparison sends a section to that same section in the common ambient. -/
theorem mapOfLE_app (h : ∀ U, D.submodule U ≤ E.submodule U) (W : X.Opens)
    (x : (D.module qc).val.obj (op W)) :
    (show E.sections W from (D.mapOfLE E qc h).val.app (op W) x).1 = x.1 := rfl

/-- The comparison commutes with the original native inclusions. -/
theorem mapOfLE_inclusion (h : ∀ U, D.submodule U ≤ E.submodule U) :
    D.mapOfLE E qc h ≫ E.inclusion qc = D.inclusion qc := by
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  rfl

/-- The original inclusion square determines the comparison uniquely. -/
theorem mapOfLE_unique (h : ∀ U, D.submodule U ≤ E.submodule U)
    (m : D.module qc ⟶ E.module qc) (square : m ≫ E.inclusion qc = D.inclusion qc) :
    m = D.mapOfLE E qc h := by
  apply (cancel_mono (E.inclusion qc)).1
  exact square.trans (D.mapOfLE_inclusion E qc h).symm

/-- The identity affine inclusions induce the identity native module map. -/
theorem mapOfLE_id : D.mapOfLE D qc (fun _ => le_rfl) = 𝟙 (D.module qc) := by
  apply (cancel_mono (D.inclusion qc)).1
  exact (D.mapOfLE_inclusion D qc (fun _ => le_rfl)).trans (Category.id_comp _).symm

/-- Composition agrees with composition of the original affine inclusions. -/
theorem mapOfLE_comp (F : AffineSubmoduleData C)
    (h : ∀ U, D.submodule U ≤ E.submodule U) (k : ∀ U, E.submodule U ≤ F.submodule U) :
    D.mapOfLE E qc h ≫ E.mapOfLE F qc k = D.mapOfLE F qc (fun U => (h U).trans (k U)) := by
  apply (cancel_mono (F.inclusion qc)).1
  calc
    (D.mapOfLE E qc h ≫ E.mapOfLE F qc k) ≫ F.inclusion qc =
        D.mapOfLE E qc h ≫ (E.mapOfLE F qc k ≫ F.inclusion qc) := Category.assoc _ _ _
    _ = D.mapOfLE E qc h ≫ E.inclusion qc :=
      congrArg (D.mapOfLE E qc h ≫ ·) (E.mapOfLE_inclusion F qc k)
    _ = D.inclusion qc := D.mapOfLE_inclusion E qc h
    _ = D.mapOfLE F qc (fun U => (h U).trans (k U)) ≫ F.inclusion qc :=
      (D.mapOfLE_inclusion F qc (fun U => (h U).trans (k U))).symm

/-- Reading the native comparison on an affine open gives the original
coefficient submodule inclusion, with its original scalar action. -/
theorem mapOfLE_affineSections (h : ∀ U, D.submodule U ≤ E.submodule U) (U : X.affineOpens) :
    (D.affineSectionsIso qc U).inv ≫ (D.mapOfLE E qc h).val.app (op U.1) ≫
      (E.affineSectionsIso qc U).hom = ModuleCat.ofHom (Submodule.inclusion (h U)) := by
  ext x
  rfl

/-- Equality of the original affine submodules constructs a native isomorphism
by the two actual section inclusions and native monomorphism cancellation. -/
def isoOfEq (h : ∀ U, D.submodule U = E.submodule U) : D.module qc ≅ E.module qc :=
  isoOfMapsOverMonos (D.inclusion qc) (E.inclusion qc)
    (D.mapOfLE E qc (fun U => (h U).le)) (E.mapOfLE D qc (fun U => (h U).ge))
    (D.mapOfLE_inclusion E qc (fun U => (h U).le))
    (E.mapOfLE_inclusion D qc (fun U => (h U).ge))

/-- The isomorphism's hom is the native map of the affine inclusions. -/
theorem isoOfEq_hom (h : ∀ U, D.submodule U = E.submodule U) :
    (D.isoOfEq E qc h).hom = D.mapOfLE E qc (fun U => (h U).le) := rfl

/-- The isomorphism's inverse is the reverse map of affine inclusions. -/
theorem isoOfEq_inv (h : ∀ U, D.submodule U = E.submodule U) :
    (D.isoOfEq E qc h).inv = E.mapOfLE D qc (fun U => (h U).ge) := rfl

/-- The native isomorphism preserves the original inclusion into the ambient. -/
theorem isoOfEq_hom_inclusion (h : ∀ U, D.submodule U = E.submodule U) :
    (D.isoOfEq E qc h).hom ≫ E.inclusion qc = D.inclusion qc :=
  D.mapOfLE_inclusion E qc (fun U => (h U).le)

/-- The reverse native isomorphism preserves the same original inclusion. -/
theorem isoOfEq_inv_inclusion (h : ∀ U, D.submodule U = E.submodule U) :
    (D.isoOfEq E qc h).inv ≫ D.inclusion qc = E.inclusion qc :=
  E.mapOfLE_inclusion D qc (fun U => (h U).ge)

end AffineSubmoduleData
end
end SHIGURE.SchemeDescent
