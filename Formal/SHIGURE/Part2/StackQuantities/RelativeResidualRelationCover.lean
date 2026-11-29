import Formal.SHIGURE.Part2.Schemes.FppfPairwiseModuleDescent

/-! # The actual common cover over two atlas legs

The original cover is pulled back along both structural legs and intersected.
Its maps into the original cover components are flat when both legs are flat.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualRelationCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u
variable {X Y : Scheme.{u}} (cover : FppfCover.{u,u} X) (a b : Y ⟶ X)

/-- The original cover pulled back along both structural legs. -/
def commonCover : FppfCover.{u,u} Y :=
  (cover.pullback₁ a).inter (cover.pullback₁ b)

/-- The common component maps to the original component on the first leg. -/
def leftLeg (i : cover.I₀ × cover.I₀) : (commonCover cover a b).X i ⟶ cover.X i.1 :=
  pullback.fst (pullback.fst a (cover.f i.1)) (pullback.fst b (cover.f i.2)) ≫
    pullback.snd a (cover.f i.1)

/-- The common component maps to the original component on the second leg. -/
def rightLeg (i : cover.I₀ × cover.I₀) : (commonCover cover a b).X i ⟶ cover.X i.2 :=
  pullback.snd (pullback.fst a (cover.f i.1)) (pullback.fst b (cover.f i.2)) ≫
    pullback.snd b (cover.f i.2)

/-- The first original component map retains its structural factorization. -/
theorem leftLeg_fac (i : cover.I₀ × cover.I₀) :
    leftLeg cover a b i ≫ cover.f i.1 = (commonCover cover a b).f i ≫ a := by
  change (pullback.fst _ _ ≫ pullback.snd a (cover.f i.1)) ≫ cover.f i.1 =
    (pullback.fst _ _ ≫ pullback.fst a (cover.f i.1)) ≫ a
  calc
    (pullback.fst _ _ ≫ pullback.snd a (cover.f i.1)) ≫ cover.f i.1 =
        pullback.fst _ _ ≫ (pullback.snd a (cover.f i.1) ≫ cover.f i.1) := Category.assoc _ _ _
    _ = pullback.fst _ _ ≫ (pullback.fst a (cover.f i.1) ≫ a) :=
      congrArg (pullback.fst (pullback.fst a (cover.f i.1))
        (pullback.fst b (cover.f i.2)) ≫ ·) (pullback.condition (f := a) (g := cover.f i.1)).symm
    _ = (pullback.fst _ _ ≫ pullback.fst a (cover.f i.1)) ≫ a := (Category.assoc _ _ _).symm

/-- The second original component map retains its structural factorization. -/
theorem rightLeg_fac (i : cover.I₀ × cover.I₀) :
    rightLeg cover a b i ≫ cover.f i.2 = (commonCover cover a b).f i ≫ b := by
  change (pullback.snd _ _ ≫ pullback.snd b (cover.f i.2)) ≫ cover.f i.2 =
    (pullback.fst _ _ ≫ pullback.fst a (cover.f i.1)) ≫ b
  calc
    (pullback.snd _ _ ≫ pullback.snd b (cover.f i.2)) ≫ cover.f i.2 =
        pullback.snd _ _ ≫ (pullback.fst b (cover.f i.2) ≫ b) := by
      simp only [Category.assoc, pullback.condition]
    _ = (pullback.fst _ _ ≫ pullback.fst a (cover.f i.1)) ≫ b := by
      rewrite [← Category.assoc, ← pullback.condition]
      rfl

/-- Pulling a flat first structural leg retains a flat map into its original component. -/
instance leftLeg_flat [Flat a] (i : cover.I₀ × cover.I₀) : Flat (leftLeg cover a b i) := by
  letI : Flat (cover.f i.2) := (cover.map_prop i.2).1
  change Flat (pullback.fst (pullback.fst a (cover.f i.1))
    (pullback.fst b (cover.f i.2)) ≫ pullback.snd a (cover.f i.1))
  infer_instance

/-- Pulling a flat second structural leg retains a flat map into its original component. -/
instance rightLeg_flat [Flat b] (i : cover.I₀ × cover.I₀) : Flat (rightLeg cover a b i) := by
  letI : Flat (cover.f i.1) := (cover.map_prop i.1).1
  change Flat (pullback.snd (pullback.fst a (cover.f i.1))
    (pullback.fst b (cover.f i.2)) ≫ pullback.snd b (cover.f i.2))
  infer_instance

end SHIGURE.StackQuantities.ResidualRelationCover
