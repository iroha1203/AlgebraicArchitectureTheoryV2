import Formal.SHIGURE.Part2.Quotient.FrameLocalCharts
import Formal.SHIGURE.Part2.Marked.AffineMarkedPullbackComparison

/-! # Actual pullback of free-sheaf automorphism coordinates

The module adjunction unit sends every named basis vector through the
actual global coefficient map. Hence the free-sheaf GL representation
is natural for every scheme morphism, including nonaffine schemes.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
universe u

/-- Actual global sections pull back through the original module adjunction unit. -/
private def moduleTopPull {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) :
    M.val.obj (op ⊤) →+ ((Scheme.Modules.pullback f).obj M).val.obj (op ⊤) where
  toFun x := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) x
  map_zero' := map_zero _
  map_add' := map_add _

/-- Actual global section pullback commutes with every module-sheaf map. -/
private theorem moduleTopPull_natural {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : X.Modules} (a : M ⟶ N) (x : M.val.obj (op ⊤)) :
    ((Scheme.Modules.pullback f).map a).val.app (op ⊤) (moduleTopPull f M x) =
      moduleTopPull f N (a.val.app (op ⊤) x) := by
  exact (congrArg (fun q => q.val.app (op ⊤) x)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)).symm

/-- The unit-sheaf pullback comparison is the actual global coefficient map. -/
private theorem unitTopPull {X Y : Scheme.{u}} (f : Y ⟶ X) (r : Γ(X, ⊤)) :
    (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom).val.app (op ⊤)
      (moduleTopPull f (SheafOfModules.unit X.ringCatSheaf) r) = f.appTop r := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  rw [Adjunction.homEquiv_apply] at h
  exact congrArg (fun q => q.val.app (op ⊤) r) h

/-- Pullback sends the original named generator through the actual coefficient map. -/
private theorem freeTopPull_generator {X Y : Scheme.{u}} (f : Y ⟶ X)
    (n : ℕ) (j : Fin n) (r : Γ(X, ⊤)) :
    (SchemeDescent.freeModuleSheafPullbackIso f n).hom.val.app (op ⊤)
      (moduleTopPull f (Marked.freeModuleSheaf X n)
        ((SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨j⟩ : ULift.{u} (Fin n))).val.app
          (op ⊤) r)) =
      (SheafOfModules.ιFree (R := Y.ringCatSheaf) (⟨j⟩ : ULift.{u} (Fin n))).val.app
        (op ⊤) (f.appTop r) := by
  let inj : SheafOfModules.unit X.ringCatSheaf ⟶ Marked.freeModuleSheaf X n :=
    SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨j⟩ : ULift.{u} (Fin n))
  have hn := moduleTopPull_natural f inj r
  have hstep := congrArg ((SchemeDescent.freeModuleSheafPullbackIso f n).hom.val.app (op ⊤)) hn.symm
  apply hstep.trans
  change ((Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf)
    (⟨j⟩ : ULift.{u} (Fin n))) ≫ (SchemeDescent.freeModuleSheafPullbackIso f n).hom).val.app
      (op ⊤) _ = _
  rw [SchemeDescent.freeModuleSheafPullbackIso_ιFree]
  exact congrArg
    ((SheafOfModules.ιFree (R := Y.ringCatSheaf) (⟨j⟩ : ULift.{u} (Fin n))).val.app (op ⊤))
    (unitTopPull f r)

/-- The actual global coordinates of a pulled-back free-sheaf section
are obtained by applying the global coefficient map to every entry. -/
private theorem freeTopPull_coordinates {X Y : Scheme.{u}} (f : Y ⟶ X)
    (n : ℕ) (x : Fin n → Γ(X, ⊤)) :
    SchemeDescent.freeModuleSheafSectionsEquiv Y ⊤ n
      ((SchemeDescent.freeModuleSheafPullbackIso f n).hom.val.app (op ⊤)
        (moduleTopPull f (Marked.freeModuleSheaf X n)
          ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm x))) =
      fun j => f.appTop (x j) := by
  classical
  have hx : (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm x =
      ∑ j : Fin n, (SheafOfModules.ιFree (R := X.ringCatSheaf)
        (⟨j⟩ : ULift.{u} (Fin n))).val.app (op ⊤) (x j) := by
    apply (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).injective
    rw [LinearEquiv.apply_symm_apply, map_sum]
    simp_rw [SchemeDescent.freeModuleSheafSectionsEquiv_ιFree]
    exact (Finset.univ_sum_single x).symm
  rw [hx, map_sum, map_sum, map_sum]
  simp_rw [freeTopPull_generator, SchemeDescent.freeModuleSheafSectionsEquiv_ιFree]
  exact Finset.univ_sum_single _

/-- The inverse finite-free comparison transports the entrywise image
back to the actual section pullback, on arbitrary test schemes. -/
private theorem freeTopPull_inverse {X Y : Scheme.{u}} (f : Y ⟶ X)
    (n : ℕ) (x : Fin n → Γ(X, ⊤)) :
    (SchemeDescent.freeModuleSheafPullbackIso f n).inv.val.app (op ⊤)
      ((SchemeDescent.freeModuleSheafSectionsEquiv Y ⊤ n).symm (fun j => f.appTop (x j))) =
      moduleTopPull f (Marked.freeModuleSheaf X n)
        ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm x) := by
  let z := moduleTopPull f (Marked.freeModuleSheaf X n)
    ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm x)
  have h := (SchemeDescent.freeModuleSheafSectionsEquiv Y ⊤ n).eq_symm_apply.mpr
    (freeTopPull_coordinates f n x)
  calc
    _ = (SchemeDescent.freeModuleSheafPullbackIso f n).inv.val.app (op ⊤)
        ((SchemeDescent.freeModuleSheafPullbackIso f n).hom.val.app (op ⊤) z) :=
      congrArg ((SchemeDescent.freeModuleSheafPullbackIso f n).inv.val.app (op ⊤)) h.symm
    _ = z := congrArg (fun q => q.val.app (op ⊤) z)
      (SchemeDescent.freeModuleSheafPullbackIso f n).hom_inv_id

/-- Pullback of an actual finite free automorphism uses its canonical
source and target free comparisons. -/
def freeSheafAutomorphismPullback {X Y : Scheme.{u}} (f : Y ⟶ X) (n : ℕ)
    (a : Aut (Marked.freeModuleSheaf X n)) : Aut (Marked.freeModuleSheaf Y n) :=
  (SchemeDescent.freeModuleSheafPullbackIso f n).symm ≪≫
    (Scheme.Modules.pullback f).mapIso a ≪≫
      SchemeDescent.freeModuleSheafPullbackIso f n

/-- The free-sheaf automorphism representation commutes with the actual
global coefficient pullback, on arbitrary schemes and in rank zero. -/
theorem freeSheafAutomorphismEquiv_natural {X Y : Scheme.{u}} (f : Y ⟶ X)
    (n : ℕ) (a : Aut (Marked.freeModuleSheaf X n)) :
    freeSheafAutomorphismEquiv Y n (freeSheafAutomorphismPullback f n a) =
      Matrix.GeneralLinearGroup.map f.appTop.hom (freeSheafAutomorphismEquiv X n a) := by
  classical
  apply Units.ext
  ext i j
  let eX := SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
  let eY := SchemeDescent.freeModuleSheafSectionsEquiv Y ⊤ n
  have hs : (fun i : Fin n => f.appTop ((Pi.single j (1 : Γ(X, ⊤)) : Fin n → Γ(X, ⊤)) i)) =
      (Pi.single j (1 : Γ(Y, ⊤)) : Fin n → Γ(Y, ⊤)) := by
    funext i
    by_cases h : i = j
    · subst i
      simp only [Pi.single_eq_same, map_one]
    · simp only [Pi.single_eq_of_ne h, map_zero]
  have hb := freeTopPull_inverse f n (Pi.single j 1)
  rw [hs] at hb
  change eY ((SchemeDescent.freeModuleSheafPullbackIso f n).hom.val.app (op ⊤)
    (((Scheme.Modules.pullback f).map a.hom).val.app (op ⊤)
      ((SchemeDescent.freeModuleSheafPullbackIso f n).inv.val.app (op ⊤)
        (eY.symm (Pi.single j 1))))) i =
    f.appTop (eX (a.hom.val.app (op ⊤) (eX.symm (Pi.single j 1))) i)
  rw [hb, moduleTopPull_natural]
  have hc := congrFun (freeTopPull_coordinates f n
    (eX (a.hom.val.app (op ⊤) (eX.symm (Pi.single j 1))))) i
  simpa only [eX, eY, LinearEquiv.symm_apply_apply] using hc

/-- A rectangular free-sheaf map acquires the entrywise section map under
pullback, with the actual finite-free comparisons at its independent ranks. -/
theorem freeSheafMapPullback_globalBasis {X Y : Scheme.{u}} (f : Y ⟶ X)
    (m n : ℕ) (H : Marked.freeModuleSheaf X m ⟶ Marked.freeModuleSheaf X n)
    (i : Fin n) (j : Fin m) :
    SchemeDescent.freeModuleSheafSectionsEquiv Y ⊤ n
      (((SchemeDescent.freeModuleSheafPullbackIso f m).inv ≫
        (Scheme.Modules.pullback f).map H ≫
        (SchemeDescent.freeModuleSheafPullbackIso f n).hom).val.app (op ⊤)
        ((SchemeDescent.freeModuleSheafSectionsEquiv Y ⊤ m).symm (Pi.single j 1))) i =
      f.appTop (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
        (H.val.app (op ⊤)
          ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m).symm (Pi.single j 1))) i) := by
  classical
  let aX := SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m
  let aY := SchemeDescent.freeModuleSheafSectionsEquiv Y ⊤ m
  let bX := SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
  let bY := SchemeDescent.freeModuleSheafSectionsEquiv Y ⊤ n
  have hs : (fun i : Fin m => f.appTop ((Pi.single j (1 : Γ(X, ⊤)) : Fin m → Γ(X, ⊤)) i)) =
      (Pi.single j (1 : Γ(Y, ⊤)) : Fin m → Γ(Y, ⊤)) := by
    funext i
    by_cases h : i = j
    · subst i
      simp only [Pi.single_eq_same, map_one]
    · simp only [Pi.single_eq_of_ne h, map_zero]
  have hb := freeTopPull_inverse f m (Pi.single j 1)
  rw [hs] at hb
  change bY ((SchemeDescent.freeModuleSheafPullbackIso f n).hom.val.app (op ⊤)
    (((Scheme.Modules.pullback f).map H).val.app (op ⊤)
      ((SchemeDescent.freeModuleSheafPullbackIso f m).inv.val.app (op ⊤)
        (aY.symm (Pi.single j 1))))) i =
    f.appTop (bX (H.val.app (op ⊤) (aX.symm (Pi.single j 1))) i)
  rw [hb, moduleTopPull_natural]
  have hc := congrFun (freeTopPull_coordinates f n
    (bX (H.val.app (op ⊤) (aX.symm (Pi.single j 1))))) i
  simpa only [bX, LinearEquiv.symm_apply_apply] using hc

end

end SHIGURE.RealizationFamilies.Quotient
