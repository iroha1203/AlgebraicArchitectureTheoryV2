import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraSheaf
import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullbackSections
import Formal.SHIGURE.Part2.Schemes.AlgebraModuleAffinePullback

/-! # Actual affine pullback of symmetric algebra sheaves

The coefficient comparison is formed from the actual affine pullback of module
sections and the given module isomorphism. Its algebra comparison is identified
with the native symmetric-algebra pullback by the original adjunction units.

## Implementation notes

Section maps for ordinary algebra sheaves are normalized with abstract algebra
objects first. The symmetric-algebra comparison is then checked on scalars and
pure generators. No source, ideal, or residual presentation enters the construction.
-/

namespace SHIGURE.SchemeDescent.SymmetricAlgebraAffinePullback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open scoped TensorProduct
noncomputable section
universe u

/-- The original algebra adjunction followed by restriction to a related open. -/
def algebraSectionPull {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B : Under Y.sheaf} (p : (pullbackAlgebra f).obj A ⟶ B)
    (U : X.Opens) (V : Y.Opens) (inside : V ≤ f ⁻¹ᵁ U) :
    A.right.val.obj (op U) →+* B.right.val.obj (op V) :=
  (B.right.val.map (homOfLE inside).op).hom.comp
    (((pullbackAlgebraAdjunction f).homEquiv A B p).right.val.app (op U)).hom

/-- Pullback of an algebra section along a composite comparison is pullback along the first
comparison followed by the second section map. -/
private theorem algebraSectionPull_comp {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B C : Under Y.sheaf}
    (p : (pullbackAlgebra f).obj A ⟶ B) (q : B ⟶ C)
    (U : X.Opens) (V : Y.Opens) (inside : V ≤ f ⁻¹ᵁ U)
    (x : A.right.val.obj (op U)) :
    algebraSectionPull f (p ≫ q) U V inside x =
      q.right.val.app (op V) (algebraSectionPull f p U V inside x) := by
  have h := congrArg (fun g => g.right.val.app (op U) x)
    ((pullbackAlgebraAdjunction f).homEquiv_naturality_right p q)
  change (((pullbackAlgebraAdjunction f).homEquiv A C (p ≫ q)).right.val.app (op U)) x =
    q.right.val.app (op (f ⁻¹ᵁ U))
      ((((pullbackAlgebraAdjunction f).homEquiv A B p).right.val.app (op U)) x) at h
  have n := congrArg (fun g => g
      ((((pullbackAlgebraAdjunction f).homEquiv A B p).right.val.app (op U)) x))
    (q.right.val.naturality (homOfLE inside).op)
  exact (congrArg (C.right.val.map (homOfLE inside).op) h).trans n.symm

/-- Pullback of a scalar section agrees with the target structure map applied to the restricted
scalar pulled along the scheme morphism. -/
private theorem algebraSectionPull_scalar {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B : Under Y.sheaf} (p : (pullbackAlgebra f).obj A ⟶ B)
    (U : X.Opens) (V : Y.Opens) (inside : V ≤ f ⁻¹ᵁ U) (r : Γ(X, U)) :
    algebraSectionPull f p U V inside (A.hom.val.app (op U) r) =
      B.hom.val.app (op V) (f.appLE U V inside r) := by
  let adj := (pullbackAlgebraAdjunction f).homEquiv A B p
  have h := congrArg (fun g => g.val.app (op U) r) adj.w.symm
  change adj.right.val.app (op U) (A.hom.val.app (op U) r) =
    B.hom.val.app (op (f ⁻¹ᵁ U)) (f.app U r) at h
  have n := congrArg (fun g => g (f.app U r))
    (B.hom.val.naturality (homOfLE inside).op)
  exact (congrArg (B.right.val.map (homOfLE inside).op) h).trans n.symm

/-- The module-adjunction mate of the algebra pullback comparison followed by a map is the
underlying direct-image map of its algebra-adjunction mate. -/
private theorem algebraUnderlyingPullback_mate {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B : Under Y.sheaf} (p : (pullbackAlgebra f).obj A ⟶ B) :
    (pullbackPushforwardAdjunction f).homEquiv (algebraUnderlyingModule A) (algebraUnderlyingModule B)
        (pullbackAlgebraUnderlyingMap f A ≫ (algebraUnderlyingFunctor Y).map p) =
      algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).homEquiv A B p) := by
  calc
    (pullbackPushforwardAdjunction f).homEquiv _ _
        (pullbackAlgebraUnderlyingMap f A ≫ (algebraUnderlyingFunctor Y).map p) =
        (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackAlgebraUnderlyingMap f A) ≫
          (pushforward f).map ((algebraUnderlyingFunctor Y).map p) :=
      (pullbackPushforwardAdjunction f).homEquiv_naturality_right _ _
    _ = algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app A) ≫
          (pushforward f).map ((algebraUnderlyingFunctor Y).map p) :=
      congrArg (· ≫ (pushforward f).map ((algebraUnderlyingFunctor Y).map p))
        (pullbackAlgebraUnderlyingMap_homEquiv f A)
    _ = algebraUnderlyingDirectImageMap f
        ((pullbackAlgebraAdjunction f).unit.app A ≫ (pushforwardAlgebra f).map p) :=
      (algebraUnderlyingDirectImageMap_comp_right f _ p).symm
    _ = algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).homEquiv A B p) :=
      congrArg (algebraUnderlyingDirectImageMap f)
        ((pullbackAlgebraAdjunction f).homEquiv_unit A B p).symm

/-- Forgetting multiplication identifies the original algebra section pull
with the actual module-pullback unit and the canonical underlying comparison. -/
theorem algebraSectionPull_eq_module {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B : Under Y.sheaf} (p : (pullbackAlgebra f).obj A ⟶ B)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : A.right.val.obj (op U.1)) :
    (pullbackAlgebraUnderlyingMap f A ≫ (algebraUnderlyingFunctor Y).map p).val.app (op V.1)
        (affinePullbackSectionsMap f (algebraUnderlyingModule A) U V inside x) =
      algebraSectionPull f p U.1 V.1 inside x := by
  let q := pullbackAlgebraUnderlyingMap f A ≫ (algebraUnderlyingFunctor Y).map p
  have h := congrArg (fun g => g.val.app (op U.1) x) (algebraUnderlyingPullback_mate f p)
  change q.val.app (op (f ⁻¹ᵁ U.1))
      (((pullbackPushforwardAdjunction f).unit.app (algebraUnderlyingModule A)).val.app (op U.1) x) =
    (((pullbackAlgebraAdjunction f).homEquiv A B p).right.val.app (op U.1)) x at h
  have n := congrArg (fun g => g
      (((pullbackPushforwardAdjunction f).unit.app (algebraUnderlyingModule A)).val.app (op U.1) x))
    (q.val.naturality (homOfLE inside).op)
  change q.val.app (op V.1)
      (((pullback f).obj (algebraUnderlyingModule A)).val.map (homOfLE inside).op
        (((pullbackPushforwardAdjunction f).unit.app (algebraUnderlyingModule A)).val.app (op U.1) x)) =
    (algebraUnderlyingModule B).val.map (homOfLE inside).op
      (q.val.app (op (f ⁻¹ᵁ U.1))
        (((pullbackPushforwardAdjunction f).unit.app (algebraUnderlyingModule A)).val.app (op U.1) x)) at n
  exact n.trans (congrArg ((algebraUnderlyingModule B).val.map (homOfLE inside).op) h)

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) {E' : Y.Modules}

/-- The actual symmetric-algebra pullback followed by the given module isomorphism. -/
def algebraIso (τ : (pullback f).obj E ≅ E') :
    (pullbackAlgebra f).obj (SymmetricAlgebraSheaf.algebra E) ≅ SymmetricAlgebraSheaf.algebra E' :=
  (SymmetricAlgebraSheaf.pullbackIso f).app E ≪≫ (SymmetricAlgebraSheaf.functor Y).mapIso τ

/-- The native algebra isomorphism exposes its two original comparison maps. -/
theorem algebraIso_hom (τ : (pullback f).obj E ≅ E') :
    (algebraIso f E τ).hom = (SymmetricAlgebraSheaf.pullbackIso f).hom.app E ≫
      SymmetricAlgebraSheaf.map τ.hom := rfl

/-- The original native section ring map, obtained from the algebra adjunction. -/
def sectionRingHom (τ : (pullback f).obj E ≅ E')
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    (SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1) →+*
      (SymmetricAlgebraSheaf.algebra E').right.val.obj (op V.1) :=
  algebraSectionPull f (algebraIso f E τ).hom U.1 V.1 inside

/-- The symmetric-algebra pullback comparison sends an original degree-one generator to the
generator associated to the pulled-back module section. -/
private theorem symmetricPullback_generator (U : X.Opens) (V : Y.Opens)
    (inside : V ≤ f ⁻¹ᵁ U) (m : E.val.obj (op U)) :
    algebraSectionPull f ((SymmetricAlgebraSheaf.pullbackIso f).hom.app E) U V inside
        ((SymmetricAlgebraSheaf.ι E).val.app (op U) m) =
      (SymmetricAlgebraSheaf.ι ((pullback f).obj E)).val.app (op V)
        (((pullback f).obj E).val.map (homOfLE inside).op
          (((pullbackPushforwardAdjunction f).unit.app E).val.app (op U) m)) := by
  have h := congrArg
    ((SymmetricAlgebraSheaf.algebra ((pullback f).obj E)).right.val.map (homOfLE inside).op)
    (SymmetricAlgebraSheaf.pullbackIso_hom_ι f E (op U) m)
  have n := PresheafOfModules.naturality_apply
    (SymmetricAlgebraSheaf.ι ((pullback f).obj E)).val (homOfLE inside).op
    (((pullbackPushforwardAdjunction f).unit.app E).val.app (op U) m)
  exact h.trans n.symm

/-- Pure generators follow the actual module pullback unit and the original τ. -/
theorem sectionRingHom_ι (τ : (pullback f).obj E ≅ E')
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (m : E.val.obj (op U.1)) :
    sectionRingHom f E τ U V inside ((SymmetricAlgebraSheaf.ι E).val.app (op U.1) m) =
      (SymmetricAlgebraSheaf.ι E').val.app (op V.1)
        (τ.hom.val.app (op V.1) (affinePullbackSectionsMap f E U V inside m)) := by
  have h := algebraSectionPull_comp f ((SymmetricAlgebraSheaf.pullbackIso f).hom.app E)
    (SymmetricAlgebraSheaf.map τ.hom) U.1 V.1 inside
    ((SymmetricAlgebraSheaf.ι E).val.app (op U.1) m)
  have hg := symmetricPullback_generator f E U.1 V.1 inside m
  have hm := SymmetricAlgebraSheaf.map_ι_apply τ.hom (op V.1)
    (affinePullbackSectionsMap f E U V inside m)
  exact h.trans ((congrArg ((SymmetricAlgebraSheaf.map τ.hom).right.val.app (op V.1)) hg).trans hm)

/-- The module coefficient equivalence uses the actual affine pullback comparison. -/
def moduleSectionsEquiv (qc : IsQuasiCoherentModule E) (τ : (pullback f).obj E ≅ E')
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    (Γ(Y, V.1) ⊗[Γ(X, U.1)] E.val.obj (op U.1)) ≃ₗ[Γ(Y, V.1)] E'.val.obj (op V.1) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  exact (affinePullbackSectionsEquiv f E qc U V inside).trans
    (((SheafOfModules.evaluation Y.ringCatSheaf (op V.1)).mapIso τ).toLinearEquiv)

/-- Unit tensors retain the actual module-pullback unit and τ on sections. -/
theorem moduleSectionsEquiv_unit (qc : IsQuasiCoherentModule E) (τ : (pullback f).obj E ≅ E')
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) (m : E.val.obj (op U.1)) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    moduleSectionsEquiv f E qc τ U V inside (1 ⊗ₜ[Γ(X, U.1)] m) =
      τ.hom.val.app (op V.1) (affinePullbackSectionsMap f E U V inside m) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  exact congrArg (τ.hom.val.app (op V.1)) (affinePullbackSectionsEquiv_unit f E qc U V inside m)

/-- The coefficient symmetric algebra commutes with the actual affine pullback. -/
def symmetricSectionsEquiv (qc : IsQuasiCoherentModule E) (τ : (pullback f).obj E ≅ E')
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    (Γ(Y, V.1) ⊗[Γ(X, U.1)] SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) ≃ₐ[Γ(Y, V.1)]
      SymmetricAlgebra Γ(Y, V.1) (E'.val.obj (op V.1)) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  exact (SHIGURE.baseChangeSymmetric Γ(Y, V.1) (E.val.obj (op U.1))).trans
    (SHIGURE.symmetricMapEquiv (moduleSectionsEquiv f E qc τ U V inside))

/-- The symmetric coefficient comparison on original pure generators. -/
theorem symmetricSectionsEquiv_unit_ι (qc : IsQuasiCoherentModule E) (τ : (pullback f).obj E ≅ E')
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) (m : E.val.obj (op U.1)) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    symmetricSectionsEquiv f E qc τ U V inside
        (1 ⊗ₜ[Γ(X, U.1)] SymmetricAlgebra.ι Γ(X, U.1) (E.val.obj (op U.1)) m) =
      SymmetricAlgebra.ι Γ(Y, V.1) (E'.val.obj (op V.1))
        (τ.hom.val.app (op V.1) (affinePullbackSectionsMap f E U V inside m)) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  change SHIGURE.symmetricMapEquiv (moduleSectionsEquiv f E qc τ U V inside)
    (SHIGURE.baseChangeSymmetric Γ(Y, V.1) (E.val.obj (op U.1))
      (1 ⊗ₜ[Γ(X, U.1)] SymmetricAlgebra.ι Γ(X, U.1) (E.val.obj (op U.1)) m)) = _
  rw [SHIGURE.baseChangeSymmetric_tmul_ι, SHIGURE.symmetricMapEquiv_ι]
  exact congrArg (SymmetricAlgebra.ι Γ(Y, V.1) (E'.val.obj (op V.1)))
    (moduleSectionsEquiv_unit f E qc τ U V inside m)

/-- The symmetric coefficient comparison on original scalar coefficients. -/
theorem symmetricSectionsEquiv_unit_scalar (qc : IsQuasiCoherentModule E)
    (τ : (pullback f).obj E ≅ E') (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) (r : Γ(X, U.1)) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    symmetricSectionsEquiv f E qc τ U V inside
        (1 ⊗ₜ[Γ(X, U.1)] algebraMap Γ(X, U.1) (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) r) =
      algebraMap Γ(Y, V.1) (SymmetricAlgebra Γ(Y, V.1) (E'.val.obj (op V.1)))
        (f.appLE U.1 V.1 inside r) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  change SHIGURE.symmetricMapEquiv (moduleSectionsEquiv f E qc τ U V inside)
    (SHIGURE.symmetricLocalizationMap Γ(Y, V.1) (E.val.obj (op U.1))
      (algebraMap Γ(X, U.1) (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) r)) = _
  rw [SHIGURE.symmetricLocalizationMap_algebraMap, AlgEquiv.commutes]
  rfl

/-- The coefficient comparison commutes with the actual native affine section
isomorphisms and the original algebra-pullback adjunction map. -/
theorem affineSectionIso_comm (qc : IsQuasiCoherentModule E) (qc' : IsQuasiCoherentModule E')
    (τ : (pullback f).obj E ≅ E') (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) (z : SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    sectionRingHom f E τ U V inside (SymmetricAlgebraSheaf.affineSectionIso E qc U z) =
      SymmetricAlgebraSheaf.affineSectionIso E' qc' V
        (symmetricSectionsEquiv f E qc τ U V inside (1 ⊗ₜ[Γ(X, U.1)] z)) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(Y, V.1) ((SymmetricAlgebraSheaf.algebra E').right.val.obj (op V.1)) :=
    ((SymmetricAlgebraSheaf.algebra E').hom.val.app (op V.1)).hom.toAlgebra
  let r := sectionRingHom f E τ U V inside
  let eU := SymmetricAlgebraSheaf.affineSectionIso E qc U
  let eV := SymmetricAlgebraSheaf.affineSectionIso E' qc' V
  let eS := symmetricSectionsEquiv f E qc τ U V inside
  have equal : r.comp eU.toRingHom = eV.toRingHom.comp
      (eS.toRingHom.comp (Algebra.TensorProduct.includeRight :
        SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1)) →ₐ[Γ(X, U.1)]
          Γ(Y, V.1) ⊗[Γ(X, U.1)] SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))).toRingHom) := by
    apply SymmetricAlgebraSheaf.ringHom_ext
    · intro a
      change r (eU (algebraMap Γ(X, U.1) _ a)) = eV (eS (1 ⊗ₜ[Γ(X, U.1)] algebraMap Γ(X, U.1) _ a))
      calc
        r (eU (algebraMap Γ(X, U.1) _ a)) =
            r ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1) a) := congrArg r (eU.commutes a)
        _ = (SymmetricAlgebraSheaf.algebra E').hom.val.app (op V.1) (f.appLE U.1 V.1 inside a) :=
          algebraSectionPull_scalar f (algebraIso f E τ).hom U.1 V.1 inside a
        _ = eV (algebraMap Γ(Y, V.1) _ (f.appLE U.1 V.1 inside a)) :=
          (eV.commutes (f.appLE U.1 V.1 inside a)).symm
        _ = eV (eS (1 ⊗ₜ[Γ(X, U.1)] algebraMap Γ(X, U.1) _ a)) :=
          congrArg eV (symmetricSectionsEquiv_unit_scalar f E qc τ U V inside a).symm
    · intro m
      change r (eU (SymmetricAlgebra.ι Γ(X, U.1) _ m)) =
        eV (eS (1 ⊗ₜ[Γ(X, U.1)] SymmetricAlgebra.ι Γ(X, U.1) _ m))
      calc
        r (eU (SymmetricAlgebra.ι Γ(X, U.1) _ m)) =
            r ((SymmetricAlgebraSheaf.ι E).val.app (op U.1) m) :=
          congrArg r (SymmetricAlgebraSheaf.affineSectionIso_ι E qc U m)
        _ = (SymmetricAlgebraSheaf.ι E').val.app (op V.1)
            (τ.hom.val.app (op V.1) (affinePullbackSectionsMap f E U V inside m)) :=
          sectionRingHom_ι f E τ U V inside m
        _ = eV (SymmetricAlgebra.ι Γ(Y, V.1) _
            (τ.hom.val.app (op V.1) (affinePullbackSectionsMap f E U V inside m))) :=
          (SymmetricAlgebraSheaf.affineSectionIso_ι E' qc' V _).symm
        _ = eV (eS (1 ⊗ₜ[Γ(X, U.1)] SymmetricAlgebra.ι Γ(X, U.1) _ m)) :=
          congrArg eV (symmetricSectionsEquiv_unit_ι f E qc τ U V inside m).symm
  exact congrArg (fun g => g z) equal

/-- Native affine symmetric-algebra sections undergo actual scalar extension. -/
def nativeSectionsEquiv (qc : IsQuasiCoherentModule E) (qc' : IsQuasiCoherentModule E')
    (τ : (pullback f).obj E ≅ E') (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    let A := SymmetricAlgebraSheaf.algebra E
    let B := SymmetricAlgebraSheaf.algebra E'
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    letI : Algebra Γ(X, U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(Y, V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
    (Γ(Y, V.1) ⊗[Γ(X, U.1)] A.right.val.obj (op U.1)) ≃ₐ[Γ(Y, V.1)] B.right.val.obj (op V.1) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(Y, V.1) ((SymmetricAlgebraSheaf.algebra E').right.val.obj (op V.1)) :=
    ((SymmetricAlgebraSheaf.algebra E').hom.val.app (op V.1)).hom.toAlgebra
  exact ((Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(Y, V.1) ≃ₐ[Γ(Y, V.1)] Γ(Y, V.1))
      (SymmetricAlgebraSheaf.affineSectionIso E qc U).symm).trans
        (symmetricSectionsEquiv f E qc τ U V inside)).trans
          (SymmetricAlgebraSheaf.affineSectionIso E' qc' V)

/-- The native tensor comparison's unit is the original native adjunction map. -/
theorem nativeSectionsEquiv_unit (qc : IsQuasiCoherentModule E) (qc' : IsQuasiCoherentModule E')
    (τ : (pullback f).obj E ≅ E') (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    let A := SymmetricAlgebraSheaf.algebra E
    let B := SymmetricAlgebraSheaf.algebra E'
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    letI : Algebra Γ(X, U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(Y, V.1) (B.right.val.obj (op V.1)) := (B.hom.val.app (op V.1)).hom.toAlgebra
    (nativeSectionsEquiv f E qc qc' τ U V inside).toRingHom.comp
      (Algebra.TensorProduct.includeRight : A.right.val.obj (op U.1) →ₐ[Γ(X, U.1)]
        Γ(Y, V.1) ⊗[Γ(X, U.1)] A.right.val.obj (op U.1)).toRingHom =
      sectionRingHom f E τ U V inside := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(Y, V.1) ((SymmetricAlgebraSheaf.algebra E').right.val.obj (op V.1)) :=
    ((SymmetricAlgebraSheaf.algebra E').hom.val.app (op V.1)).hom.toAlgebra
  apply RingHom.ext
  intro x
  let z := (SymmetricAlgebraSheaf.affineSectionIso E qc U).symm x
  change SymmetricAlgebraSheaf.affineSectionIso E' qc' V
    (symmetricSectionsEquiv f E qc τ U V inside
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(Y, V.1) ≃ₐ[Γ(Y, V.1)] Γ(Y, V.1))
        (SymmetricAlgebraSheaf.affineSectionIso E qc U).symm) (1 ⊗ₜ[Γ(X, U.1)] x))) = _
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change SymmetricAlgebraSheaf.affineSectionIso E' qc' V
    (symmetricSectionsEquiv f E qc τ U V inside (1 ⊗ₜ[Γ(X, U.1)] z)) = _
  calc
    SymmetricAlgebraSheaf.affineSectionIso E' qc' V
        (symmetricSectionsEquiv f E qc τ U V inside (1 ⊗ₜ[Γ(X, U.1)] z)) =
      sectionRingHom f E τ U V inside (SymmetricAlgebraSheaf.affineSectionIso E qc U z) :=
        (affineSectionIso_comm f E qc qc' τ U V inside z).symm
    _ = sectionRingHom f E τ U V inside x :=
      congrArg (sectionRingHom f E τ U V inside)
        ((SymmetricAlgebraSheaf.affineSectionIso E qc U).apply_symm_apply x)

/-- The native symmetric-algebra pullback comparison on underlying modules. -/
def underlyingModuleIso (qc : IsQuasiCoherentModule E) (τ : (pullback f).obj E ≅ E') :
    (pullback f).obj (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)) ≅
      algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E') :=
  pullbackAlgebraUnderlyingModuleIso f (SymmetricAlgebraSheaf.algebra E)
      (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qc) ≪≫
    (algebraUnderlyingFunctor Y).mapIso (algebraIso f E τ)

/-- The native module comparison uses the canonical underlying-algebra mate. -/
theorem underlyingModuleIso_hom (qc : IsQuasiCoherentModule E) (τ : (pullback f).obj E ≅ E') :
    (underlyingModuleIso f E qc τ).hom =
      pullbackAlgebraUnderlyingMap f (SymmetricAlgebraSheaf.algebra E) ≫
        (algebraUnderlyingFunctor Y).map (algebraIso f E τ).hom := rfl

/-- The actual module comparison and its pullback unit read the original
native algebra section map. This connects the tensor algebra comparison to
native submodule pullback without an ambient compatibility certificate. -/
theorem underlyingModuleIso_sections (qc : IsQuasiCoherentModule E)
    (τ : (pullback f).obj E ≅ E') (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) (x : (SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :
    (underlyingModuleIso f E qc τ).hom.val.app (op V.1)
      (affinePullbackSectionsMap f (algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra E)) U V inside x) =
      sectionRingHom f E τ U V inside x := by
  exact algebraSectionPull_eq_module f (algebraIso f E τ).hom U V inside x

end
end SHIGURE.SchemeDescent.SymmetricAlgebraAffinePullback
