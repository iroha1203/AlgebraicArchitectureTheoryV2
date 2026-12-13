import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart
import Formal.SHIGURE.Part2.Schemes.FppfBaseMaps

/-! # Descent of the original equation-and-unit candidate charts

The inverse coordinate is generated from the original unit condition. Its
transport follows from the unit equation. Compatible local points on
an fppf cover recover a unique global point together with its inverses.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialEvaluationChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial

variable {k : Type u} [CommRing k] (P : PolynomialEvaluationChart k)
  {R : Type u} [CommRing R] [Algebra k R]

/-- The inverse generated from an independent point satisfies the original unit equation. -/
theorem extendedPoint_inverse_mul (x : P.Point (R := R)) (j : Fin P.unitCount) :
    P.extendedPoint x (.inr j) * aeval x.val (P.unitValue j) = 1 :=
  (x.property.2 j).val_inv_mul

/-- Every algebra map carries the generated inverse to the generated inverse of the transported unit. -/
theorem extendedPoint_map_inverse {S : Type u} [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : P.Point (R := R)) (j : Fin P.unitCount) :
    f (P.extendedPoint x (.inr j)) = P.extendedPoint (P.mapPoint f x) (.inr j) := by
  have mapped (l : Fin P.unitCount) :
      f (P.extendedPoint x (.inr l)) * aeval (P.mapPoint f x).val (P.unitValue l) = 1 := by
    change f (P.extendedPoint x (.inr l)) *
      aeval (fun i => f (x.val i)) (P.unitValue l) = 1
    rw [← MvPolynomial.comp_aeval_apply, ← map_mul, P.extendedPoint_inverse_mul, map_one]
  exact congrFun (P.inverse_variables_unique (P.mapPoint f x).val
    (fun l => f (P.extendedPoint x (.inr l)))
    (fun l => P.extendedPoint (P.mapPoint f x) (.inr l)) mapped
    (fun l => P.extendedPoint_inverse_mul (P.mapPoint f x) l)) j

/-- The original coordinate tuple, including its generated inverses, is natural on all base-scheme tests. -/
theorem schemePointEquiv_precomp
    {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T)
    (g : T ⟶ SHIGURE.specOver P.CoordinateRing) :
    letI := SHIGURE.globalSectionsAlgebra T
    letI := SHIGURE.globalSectionsAlgebra T'
    P.schemePointEquiv T' (f ≫ g) =
      P.mapPoint (SHIGURE.globalSectionsMap f) (P.schemePointEquiv T g) := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra T'
  change P.pointEquiv (SHIGURE.specOverPointEquiv T' P.CoordinateRing (f ≫ g)) = _
  rw [SHIGURE.specOverPointEquiv_precomp, P.pointEquiv_natural]
  rfl

/-- Over the same fixed chart, two inverse families satisfying the original equations coincide on every overlap. -/
theorem inverse_overlap_unique (x : P.Point (R := R))
    (t : Fin P.unitCount → R)
    (equations : ∀ j, t j * aeval x.val (P.unitValue j) = 1) :
    t = fun j => P.extendedPoint x (.inr j) :=
  P.inverse_variables_unique x.val t (fun j => P.extendedPoint x (.inr j))
    equations (fun j => P.extendedPoint_inverse_mul x j)

/-- Independent equation-and-unit tuples over the global section algebra of an original test scheme. -/
abbrev TestPoint (T : Over (Spec (CommRingCat.of k))) : Type u :=
  letI := SHIGURE.globalSectionsAlgebra T
  P.Point (R := Γ(T.left, ⊤))

/-- Restrict the original tuple to a test scheme, generating its inverse entries from the transported unit condition. -/
def restrictTestPoint {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T)
    (x : P.TestPoint T) : P.TestPoint T' := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra T'
  exact P.mapPoint (SHIGURE.globalSectionsMap f) x

/-- The test over the original base ring on a member of the actual cover. -/
def coverTest (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left)
    (i : cover.I₀) : Over (Spec (CommRingCat.of k)) :=
  Over.mk (cover.f i ≫ T.hom)

/-- The original covering arrow retains its original triangle over Spec k. -/
def coverTestMap (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left)
    (i : cover.I₀) : coverTest T cover i ⟶ T :=
  Over.homMk (cover.f i) rfl

/-- Compatible original local tuples yield exactly one independent global tuple, retaining every original local value. -/
theorem existsUnique_testPoint_of_fppf
    (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left)
    (L : ∀ i, P.TestPoint (coverTest T cover i))
    (compatible : Presieve.Arrows.Compatible
      (yoneda.obj (SHIGURE.specOver P.CoordinateRing).left) cover.f
      (fun i => ((P.schemePointEquiv (coverTest T cover i)).symm (L i)).left)) :
    ∃! x : P.TestPoint T, ∀ i, P.restrictTestPoint (coverTestMap T cover i) x = L i := by
  letI := SHIGURE.globalSectionsAlgebra T
  let maps (i : cover.I₀) := (P.schemePointEquiv (coverTest T cover i)).symm (L i)
  letI : IsAffine (@SHIGURE.specOver k _ P.CoordinateRing _ _).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of P.CoordinateRing)))
  obtain ⟨g, hg, unique⟩ := SchemeDescent.fppfAffineTargetMaps_existUnique_onAnyBase
    cover (fun i => (maps i).left) compatible
  have over : g ≫ (SHIGURE.specOver P.CoordinateRing).hom = T.hom := by
    apply SchemeDescent.fppfCover_hom_ext cover
    intro i
    rw [← Category.assoc, hg i]
    exact Over.w (maps i)
  let G : T ⟶ SHIGURE.specOver P.CoordinateRing := Over.homMk g over
  have maps_eq (i : cover.I₀) : coverTestMap T cover i ≫ G = maps i := by
    apply Over.OverMorphism.ext
    exact hg i
  let x : P.TestPoint T := P.schemePointEquiv T G
  have recovery (i : cover.I₀) : P.restrictTestPoint (coverTestMap T cover i) x = L i := by
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
    change P.mapPoint (SHIGURE.globalSectionsMap (coverTestMap T cover i))
      (P.schemePointEquiv T G) = L i
    rw [← P.schemePointEquiv_precomp, maps_eq]
    exact (P.schemePointEquiv (coverTest T cover i)).apply_symm_apply (L i)
  refine ⟨x, recovery, ?_⟩
  intro y hy
  apply (P.schemePointEquiv T).symm.injective
  change (P.schemePointEquiv T).symm y =
    (P.schemePointEquiv T).symm (P.schemePointEquiv T G)
  rw [Equiv.symm_apply_apply]
  apply Over.OverMorphism.ext
  apply unique
  intro i
  letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
  have localEq : P.schemePointEquiv (coverTest T cover i)
      (coverTestMap T cover i ≫ (P.schemePointEquiv T).symm y) = L i := by
    rw [P.schemePointEquiv_precomp, Equiv.apply_symm_apply]
    exact hy i
  have whole : coverTestMap T cover i ≫ (P.schemePointEquiv T).symm y = maps i :=
    (P.schemePointEquiv (coverTest T cover i)).injective
      (localEq.trans ((P.schemePointEquiv (coverTest T cover i)).apply_symm_apply (L i)).symm)
  exact congrArg (fun m => m.left) whole

/-- The original tuple-to-Spec map commutes with restricting a test, retaining the entire original scheme morphism. -/
theorem schemePointEquiv_symm_restrict
    {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T) (x : P.TestPoint T) :
    (P.schemePointEquiv T').symm (P.restrictTestPoint f x) =
      f ≫ (P.schemePointEquiv T).symm x := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra T'
  apply (P.schemePointEquiv T').injective
  rw [Equiv.apply_symm_apply, P.schemePointEquiv_precomp, Equiv.apply_symm_apply]
  rfl

/-- Restricting one independent original point gives actual compatible local chart maps on every fppf cover. -/
theorem restrictTestPoint_compatible
    (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left) (x : P.TestPoint T) :
    Presieve.Arrows.Compatible (yoneda.obj (SHIGURE.specOver P.CoordinateRing).left) cover.f
      (fun i => ((P.schemePointEquiv (coverTest T cover i)).symm
        (P.restrictTestPoint (coverTestMap T cover i) x)).left) := by
  intro i j Y p q w
  change p ≫ ((P.schemePointEquiv (coverTest T cover i)).symm
      (P.restrictTestPoint (coverTestMap T cover i) x)).left =
    q ≫ ((P.schemePointEquiv (coverTest T cover j)).symm
      (P.restrictTestPoint (coverTestMap T cover j) x)).left
  rw [P.schemePointEquiv_symm_restrict, P.schemePointEquiv_symm_restrict]
  change p ≫ cover.f i ≫ ((P.schemePointEquiv T).symm x).left =
    q ≫ cover.f j ≫ ((P.schemePointEquiv T).symm x).left
  rw [← Category.assoc, ← Category.assoc, w]

/-- Whole recovery of a local independent tuple also recovers its originally generated inverse, without extra witness data. -/
theorem testPoint_inverse_local_recovery
    (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left)
    (L : ∀ i, P.TestPoint (coverTest T cover i)) (x : P.TestPoint T)
    (recovery : ∀ i, P.restrictTestPoint (coverTestMap T cover i) x = L i)
    (i : cover.I₀) (j : Fin P.unitCount) :
    letI := SHIGURE.globalSectionsAlgebra T
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
    SHIGURE.globalSectionsMap (coverTestMap T cover i) (P.extendedPoint x (.inr j)) =
      P.extendedPoint (L i) (.inr j) := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
  rw [P.extendedPoint_map_inverse]
  exact congrArg (fun z => P.extendedPoint z (.inr j)) (recovery i)

/-- Identity coefficient transport retains the originally generated inverse. -/
theorem extendedPoint_inverse_identity (x : P.Point (R := R)) (j : Fin P.unitCount) :
    P.extendedPoint (P.mapPoint (AlgHom.id k R) x) (.inr j) = P.extendedPoint x (.inr j) :=
  (P.extendedPoint_map_inverse (AlgHom.id k R) x j).symm

/-- Two coefficient changes give the same inverse as their composite, with the intermediate original point retained. -/
theorem extendedPoint_inverse_two_step {S T : Type u}
    [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) (x : P.Point (R := R)) (j : Fin P.unitCount) :
    g (P.extendedPoint (P.mapPoint f x) (.inr j)) =
      P.extendedPoint (P.mapPoint (g.comp f) x) (.inr j) := by
  rw [← P.extendedPoint_map_inverse f x j]
  exact P.extendedPoint_map_inverse (g.comp f) x j

/-- Three coefficient changes satisfy the original triple-overlap inverse cocycle by uniqueness. -/
theorem extendedPoint_inverse_three_step {S T U : Type u}
    [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) (h : T →ₐ[k] U)
    (x : P.Point (R := R)) (j : Fin P.unitCount) :
    h (g (P.extendedPoint (P.mapPoint f x) (.inr j))) =
      P.extendedPoint (P.mapPoint (h.comp (g.comp f)) x) (.inr j) := by
  rw [← P.extendedPoint_map_inverse f x j]
  exact P.extendedPoint_map_inverse (h.comp (g.comp f)) x j

/-- If a legal change rescales the original unit value, its inverse transforms contragrediently rather than staying fixed. -/
theorem extendedPoint_inverse_rescale (x y : P.Point (R := R)) (u : Fin P.unitCount → Rˣ)
    (values : ∀ j, aeval y.val (P.unitValue j) = (u j : R) * aeval x.val (P.unitValue j)) :
    (fun j => P.extendedPoint y (.inr j)) =
      (fun j => (↑((u j)⁻¹) : R) * P.extendedPoint x (.inr j)) := by
  apply P.inverse_variables_unique y.val
  · intro j
    exact P.extendedPoint_inverse_mul y j
  · intro j
    rw [values j, mul_mul_mul_comm, Units.inv_mul, P.extendedPoint_inverse_mul, one_mul]

end SHIGURE.ConstrainedChanges.PolynomialEvaluationChart
