import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartDescent

/-! # Reflection of finite polynomial conditions on the actual fppf cover

For a framed coordinate tuple, the extra vanishing and unit conditions
are fppf local. Uniqueness of the inverse comes from the existing affine
chart construction. One can apply this result in any frame, after
transporting the tuple on overlaps by the original GL comparisons.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialEvaluationChart

open AlgebraicGeometry CategoryTheory SchemeDescent MvPolynomial

variable {k : Type u} [CommRing k]

/-- Global sections compose as algebra maps on the original over category. -/
private theorem sectionsMap_comp {T U V : Over (Spec (.of k))}
    (f : U ⟶ T) (g : V ⟶ U) :
    letI := SHIGURE.globalSectionsAlgebra T
    letI := SHIGURE.globalSectionsAlgebra U
    letI := SHIGURE.globalSectionsAlgebra V
    SHIGURE.globalSectionsMap (g ≫ f) =
      (SHIGURE.globalSectionsMap g).comp (SHIGURE.globalSectionsMap f) := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra U
  letI := SHIGURE.globalSectionsAlgebra V
  apply AlgHom.ext
  intro x
  change (Scheme.Γ.map (g.left ≫ f.left).op).hom x =
    (Scheme.Γ.map g.left.op).hom ((Scheme.Γ.map f.left.op).hom x)
  rw [CategoryTheory.op_comp, Functor.map_comp]
  rfl

/-- A regular function is detected on the original fppf covering family
by viewing it as an actual relative affine-line morphism. -/
private theorem sections_eq_of_fppf (T : Over (Spec (.of k))) (cover : FppfCover.{u,v} T.left)
    (a b : Γ(T.left, ⊤))
    (h : ∀ i, SHIGURE.globalSectionsMap (coverTestMap T cover i) a =
      SHIGURE.globalSectionsMap (coverTestMap T cover i) b) : a = b := by
  letI := SHIGURE.globalSectionsAlgebra T
  let e := SHIGURE.specOverPointEquiv T (MvPolynomial Unit k)
  let A := e.symm (aeval (fun (_ : Unit) => a))
  let B := e.symm (aeval (fun (_ : Unit) => b))
  have hAB : A = B := by
    apply Over.OverMorphism.ext
    apply fppfCover_hom_ext cover
    intro i
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
    let f := coverTestMap T cover i
    have eq : f ≫ A = f ≫ B := by
      apply (SHIGURE.specOverPointEquiv (coverTest T cover i) (MvPolynomial Unit k)).injective
      rw [SHIGURE.specOverPointEquiv_precomp, SHIGURE.specOverPointEquiv_precomp]
      change (SHIGURE.globalSectionsMap f).comp (e (e.symm _)) =
        (SHIGURE.globalSectionsMap f).comp (e (e.symm _))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply MvPolynomial.algHom_ext
      intro j
      simpa only [AlgHom.comp_apply, aeval_X, f] using h i
    exact congrArg (fun p => p.left) eq
  have eq := congrArg e hAB
  change e (e.symm _) = e (e.symm _) at eq
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at eq
  have value := congrArg (fun f : MvPolynomial Unit k →ₐ[k] Γ(T.left, ⊤) => f (X ())) eq
  simpa only [aeval_X] using value

/-- The original conditions on a coordinate tuple over a test are reflected
by restriction to its actual fppf cover. This form applies to any chosen
frame, so changing a frame need only preserve the predicates. -/
theorem pointCondition_of_fppf (P : PolynomialEvaluationChart k)
    (T : Over (Spec (.of k))) (cover : FppfCover.{u,v} T.left)
    (x : Fin P.coordinateCount → Γ(T.left, ⊤))
    (h : ∀ i, letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
      P.PointCondition (fun j => SHIGURE.globalSectionsMap (coverTestMap T cover i) (x j))) :
    letI := SHIGURE.globalSectionsAlgebra T
    P.PointCondition x := by
  letI := SHIGURE.globalSectionsAlgebra T
  let L (i : cover.I₀) : P.TestPoint (coverTest T cover i) :=
    ⟨fun j => SHIGURE.globalSectionsMap (coverTestMap T cover i) (x j), h i⟩
  have compatible : Presieve.Arrows.Compatible
      (yoneda.obj (SHIGURE.specOver P.CoordinateRing).left) cover.f
      (fun i => ((P.schemePointEquiv (coverTest T cover i)).symm (L i)).left) := by
    intro i j Y a b w
    let U := Over.mk (a ≫ (coverTest T cover i).hom)
    let p : U ⟶ coverTest T cover i := Over.homMk a rfl
    let q : U ⟶ coverTest T cover j := Over.homMk b (by
      change b ≫ cover.f j ≫ T.hom = a ≫ cover.f i ≫ T.hom
      simpa only [Category.assoc] using congrArg (fun c => c ≫ T.hom) w.symm)
    have base : p ≫ coverTestMap T cover i = q ≫ coverTestMap T cover j := by
      apply Over.OverMorphism.ext
      exact w
    have eq : P.restrictTestPoint p (L i) = P.restrictTestPoint q (L j) := by
      apply Subtype.ext
      funext c
      change SHIGURE.globalSectionsMap p
          (SHIGURE.globalSectionsMap (coverTestMap T cover i) (x c)) =
        SHIGURE.globalSectionsMap q
          (SHIGURE.globalSectionsMap (coverTestMap T cover j) (x c))
      simp only [← AlgHom.comp_apply, ← sectionsMap_comp, base]
    have mapEq :=
      (P.schemePointEquiv_symm_restrict p (L i)).symm.trans
        ((congrArg (P.schemePointEquiv U).symm eq).trans
          (P.schemePointEquiv_symm_restrict q (L j)))
    exact congrArg (fun m => m.left) mapEq
  obtain ⟨y, hy, _⟩ := P.existsUnique_testPoint_of_fppf T cover L compatible
  have same : y.val = x := by
    funext j
    apply sections_eq_of_fppf T cover
    intro i
    exact congrArg (fun z : P.TestPoint (coverTest T cover i) => z.val j) (hy i)
  exact same ▸ y.property

end SHIGURE.ConstrainedChanges.PolynomialEvaluationChart
