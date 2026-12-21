import Formal.SHIGURE.Part7.LocalReconstruction.EquivalenceFamilies

/-! # All total arrows under a change of presentation (§22.2)

## Implementation notes

Keep the interpretation as the first component of the local arrow. Its
second component can be any local arrow into the specified pullback. The
reading square gives a bijection at native endpoints and the assembly
square gives the converse bijection at arbitrary local endpoints. Using
the two actual squares avoids requiring equality of the endpoints after
either round trip. The formulas for identities and composition use the
comparisons from Setting 7.1, including their precise directions.
-/

noncomputable section

universe b j h i v u w z

namespace SHIGURE.Reconstruction.EquivalenceFamily

open CategoryTheory SemanticChanges

variable {B : Type b} [Category.{h} B] {J : Type j} [Category.{i} J]
    (F : CoefficientTheoryFamily.{b,j,h,i,v,u} B J)
    {L : B → J → Cat.{w,z}} (e : ∀ R X, F.fiber R X ≌ L R X)
    (R : B) {X Y Z : J}

section Reading

/-- For a fixed interpretation read all states, changing just the target
along the inverse of the reading square. -/
def readState (f : X ⟶ Y) (x : F.fiber R X) (y : F.fiber R Y) :
    (x ⟶ (F.theoryPullback R f).obj y) ≃
      ((e R X).functor.obj x ⟶ (pull F e R f).obj ((e R Y).functor.obj y)) :=
  (e R X).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr (Iso.refl _) ((pullReading F e R f).app y).symm)

/-- The local graph uses the given reading on the entire state arrow. -/
theorem readState_apply (f : X ⟶ Y) (x : F.fiber R X) (y : F.fiber R Y)
    (p : x ⟶ (F.theoryPullback R f).obj y) :
    readState F e R f x y p = (e R X).functor.map p ≫ (pullReading F e R f).inv.app y :=
  Category.id_comp _

/-- On the reading side, reverse both vertical maps of the compositor square. -/
private theorem read_compositor (f : X ⟶ Y) (g : Y ⟶ Z) (z : F.fiber R Z) :
    (e R X).functor.map ((F.theoryComposition R f g).hom.app z) ≫
        (pullReading F e R (f ≫ g)).inv.app z =
      (pullReading F e R f).inv.app ((F.theoryPullback R g).obj z) ≫
        (pull F e R f).map ((pullReading F e R g).inv.app z) ≫
        (theoryComposition F e R f g).hom.app ((e R Z).functor.obj z) := by
  let a := (pullReading F e R f).app ((F.theoryPullback R g).obj z)
  let c := (pull F e R f).mapIso ((pullReading F e R g).app z)
  let d := (pullReading F e R (f ≫ g)).app z
  let p := (e R X).functor.map ((F.theoryComposition R f g).hom.app z)
  let q := (theoryComposition F e R f g).hom.app ((e R Z).functor.obj z)
  have s : q ≫ d.hom = (c.hom ≫ a.hom) ≫ p :=
    NatTrans.congr_app (congrArg Iso.hom ((theoryComposition_iff F e R f g _).mp rfl).1) z
  change p ≫ d.inv = a.inv ≫ c.inv ≫ q
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, s, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

/-- Local composition applies the local theory functor to the second graph.
This equation holds for arbitrary state arrows, even if neither is invertible. -/
theorem readState_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : F.fiber R X) (y : F.fiber R Y) (z : F.fiber R Z)
    (p : x ⟶ (F.theoryPullback R f).obj y) (q : y ⟶ (F.theoryPullback R g).obj z) :
    readState F e R (f ≫ g) x z
        (p ≫ (F.theoryPullback R f).map q ≫ (F.theoryComposition R f g).hom.app z) =
      readState F e R f x y p ≫ (pull F e R f).map (readState F e R g y z q) ≫
        (theoryComposition F e R f g).hom.app ((e R Z).functor.obj z) := by
  have n := (pullReading F e R f).inv.naturality_assoc q
    ((pull F e R f).map ((pullReading F e R g).inv.app z) ≫
      (theoryComposition F e R f g).hom.app ((e R Z).functor.obj z))
  simp only [Functor.comp_map] at n
  simp only [readState_apply, Functor.map_comp, Category.assoc, read_compositor, n]

end Reading

section Assembly

/-- At arbitrary local endpoints the assembly square recovers every state arrow. -/
def assembleState (f : X ⟶ Y) (x : L R X) (y : L R Y) :
    (x ⟶ (pull F e R f).obj y) ≃
      ((e R X).inverse.obj x ⟶ (F.theoryPullback R f).obj ((e R Y).inverse.obj y)) :=
  (e R X).fullyFaithfulInverse.homEquiv.trans
    (Iso.homCongr (Iso.refl _) ((pullAssembly F e R f).app y))

/-- The change of target is now the forward map of the assembly square. -/
theorem assembleState_apply (f : X ⟶ Y) (x : L R X) (y : L R Y)
    (p : x ⟶ (pull F e R f).obj y) :
    assembleState F e R f x y p = (e R X).inverse.map p ≫ (pullAssembly F e R f).hom.app y :=
  Category.id_comp _

/-- The assembled compositor is the given one evaluated at the assembled endpoint. -/
private theorem assemble_compositor (f : X ⟶ Y) (g : Y ⟶ Z) (z : L R Z) :
    (e R X).inverse.map ((theoryComposition F e R f g).hom.app z) ≫
        (pullAssembly F e R (f ≫ g)).hom.app z =
      (pullAssembly F e R f).hom.app ((pull F e R g).obj z) ≫
        (F.theoryPullback R f).map ((pullAssembly F e R g).hom.app z) ≫
        (F.theoryComposition R f g).hom.app ((e R Z).inverse.obj z) := by
  rw [← Category.assoc]
  exact NatTrans.congr_app (congrArg Iso.hom ((theoryComposition_iff F e R f g _).mp rfl).2) z

/-- The native composite of two assembled graphs uses the original pullback and its κ. -/
theorem assembleState_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : L R X) (y : L R Y) (z : L R Z)
    (p : x ⟶ (pull F e R f).obj y) (q : y ⟶ (pull F e R g).obj z) :
    assembleState F e R (f ≫ g) x z
        (p ≫ (pull F e R f).map q ≫ (theoryComposition F e R f g).hom.app z) =
      assembleState F e R f x y p ≫
        (F.theoryPullback R f).map (assembleState F e R g y z q) ≫
          (F.theoryComposition R f g).hom.app ((e R Z).inverse.obj z) := by
  have n := (pullAssembly F e R f).hom.naturality_assoc q
    ((F.theoryPullback R f).map ((pullAssembly F e R g).hom.app z) ≫
      (F.theoryComposition R f g).hom.app ((e R Z).inverse.obj z))
  simp only [Functor.comp_map] at n
  simp only [assembleState_apply, Functor.map_comp, Category.assoc, assemble_compositor, n]

end Assembly

section Total

open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- A local arrow at two specified endpoints. Its interpretation is retained separately. -/
abbrev Graph (x : L R X) (y : L R Y) :=
  Σ f : X ⟶ Y, x ⟶ (pull F e R f).obj y

/-- At the identity interpretation the graph uses the local unit. -/
def diagonal (x : L R X) : Graph F e R x x :=
  ⟨𝟙 X, (theoryUnit F e R X).hom.app x⟩

/-- Compose the two explicit interpretations and pull back the second graph. -/
def compose {x : L R X} {y : L R Y} {z : L R Z}
    (p : Graph F e R x y) (q : Graph F e R y z) : Graph F e R x z :=
  ⟨p.1 ≫ q.1, p.2 ≫ (pull F e R p.1).map q.2 ≫ (theoryComposition F e R p.1 q.1).hom.app z⟩

variable (A D E : TotalCategory (F.obj ⟨R⟩))

/-- The local object at the theory recorded in the actual total construction. -/
abbrev readObject (A : TotalCategory (F.obj ⟨R⟩)) : L R A.base :=
  (e R A.base).functor.obj A.fiber

/-- Equation (22.2) for actual arrows of the total category of Setting 7.1. -/
def homEquiv : (A ⟶ D) ≃ Graph F e R (readObject F e R A) (readObject F e R D) where
  toFun p := ⟨p.base, readState F e R p.base A.fiber D.fiber p.fiber⟩
  invFun q := ⟨q.1, (readState F e R q.1 A.fiber D.fiber).symm q.2⟩
  left_inv p := congrArg (fun h => (⟨p.base, h⟩ : A ⟶ D))
    ((readState F e R p.base A.fiber D.fiber).symm_apply_apply p.fiber)
  right_inv q := congrArg (Sigma.mk q.1)
    ((readState F e R q.1 A.fiber D.fiber).apply_symm_apply q.2)

/-- Even when two interpretations give the same action on a particular object,
the bijection retains the actual interpretation. -/
theorem homEquiv_base (p : A ⟶ D) : (homEquiv F e R A D p).1 = p.base := rfl

/-- The second component is the given state map read with the target identified. -/
theorem homEquiv_state (p : A ⟶ D) :
    (homEquiv F e R A D p).2 = (e R A.base).functor.map p.fiber ≫
      (pullReading F e R p.base).inv.app D.fiber :=
  readState_apply F e R p.base A.fiber D.fiber p.fiber

/-- Restricting the correspondence to any specified interpretation is still a bijection. -/
def fixedHomEquiv (f : A.base ⟶ D.base) :
    { p : A ⟶ D // p.base = f } ≃
      { q : Graph F e R (readObject F e R A) (readObject F e R D) // q.1 = f } :=
  (homEquiv F e R A D).subtypeEquiv (fun _ => Iff.rfl)

/-- The identity state comparison in the original category reads as the local unit. -/
theorem homEquiv_id :
    homEquiv F e R A A (𝟙 A) = diagonal F e R (readObject F e R A) := by
  have s := NatTrans.congr_app (congrArg Iso.hom ((theoryUnit_iff F e R A.base _).mp rfl).1)
    A.fiber
  refine congrArg (Sigma.mk (𝟙 A.base)) ?_
  change readState F e R (𝟙 A.base) A.fiber A.fiber
    ((F.theoryUnit R A.base).hom.app A.fiber) = _
  rw [readState_apply]
  exact (Iso.comp_inv_eq ((pullReading F e R (𝟙 A.base)).app A.fiber)).mpr s.symm

/-- Recover the interpretation and the pulled-back composite simultaneously. -/
theorem homEquiv_comp (p : A ⟶ D) (q : D ⟶ E) :
    homEquiv F e R A E (p ≫ q) =
      compose F e R (homEquiv F e R A D p) (homEquiv F e R D E q) :=
  congrArg (Sigma.mk (p.base ≫ q.base))
    (readState_comp F e R p.base q.base A.fiber D.fiber E.fiber p.fiber q.fiber)

/-- Assemble an arbitrary local endpoint at its own recorded theory. -/
def assembleObject (x : L R X) : TotalCategory (F.obj ⟨R⟩) :=
  ⟨X, (e R X).inverse.obj x⟩

variable (x : L R X) (y : L R Y) (z : L R Z)

/-- The reversed comparison on arbitrary local objects also recovers all total arrows. -/
def assemblyEquiv :
    Graph F e R x y ≃ (assembleObject F e R x ⟶ assembleObject F e R y) where
  toFun p := ⟨p.1, assembleState F e R p.1 x y p.2⟩
  invFun q := ⟨q.base, (assembleState F e R q.base x y).symm q.fiber⟩
  left_inv p := congrArg (Sigma.mk p.1) ((assembleState F e R p.1 x y).symm_apply_apply p.2)
  right_inv q := congrArg
    (fun h => (⟨q.base, h⟩ : assembleObject F e R x ⟶ assembleObject F e R y))
    ((assembleState F e R q.base x y).apply_symm_apply q.fiber)

/-- The recovered pair has the prescribed interpretation and the prescribed state component. -/
theorem assemblyEquiv_apply (p : Graph F e R x y) :
    (assemblyEquiv F e R x y p).base = p.1 ∧
      (assemblyEquiv F e R x y p).fiber =
        (e R X).inverse.map p.2 ≫ (pullAssembly F e R p.1).hom.app y :=
  ⟨rfl, assembleState_apply F e R p.1 x y p.2⟩

/-- The opposite unit square identifies the diagonal on every local object. -/
theorem assemblyEquiv_id :
    assemblyEquiv F e R x x (diagonal F e R x) = 𝟙 (assembleObject F e R x) := by
  refine congrArg (fun h => (⟨𝟙 X, h⟩ : assembleObject F e R x ⟶ assembleObject F e R x)) ?_
  change assembleState F e R (𝟙 X) x x ((theoryUnit F e R X).hom.app x) = _
  rw [assembleState_apply]
  exact NatTrans.congr_app (congrArg Iso.hom ((theoryUnit_iff F e R X _).mp rfl).2) x

/-- Assembling a composite of local pairs recovers the real composition in Setting 7.1. -/
theorem assemblyEquiv_comp (p : Graph F e R x y) (q : Graph F e R y z) :
    assemblyEquiv F e R x z (compose F e R p q) =
      assemblyEquiv F e R x y p ≫ assemblyEquiv F e R y z q :=
  congrArg (fun h => (⟨p.1 ≫ q.1, h⟩ : assembleObject F e R x ⟶ assembleObject F e R z))
    (assembleState_comp F e R p.1 q.1 x y z p.2 q.2)

/-- The local identity at the source is a left identity for every pair. -/
theorem diagonal_comp (p : Graph F e R x y) :
    compose F e R (diagonal F e R x) p = p := by
  apply (assemblyEquiv F e R x y).injective
  rw [assemblyEquiv_comp, assemblyEquiv_id, Category.id_comp]

/-- The corresponding right identity includes the target theory unit. -/
theorem comp_diagonal (p : Graph F e R x y) :
    compose F e R p (diagonal F e R y) = p := by
  apply (assemblyEquiv F e R x y).injective
  rw [assemblyEquiv_comp, assemblyEquiv_id, Category.comp_id]

/-- The two composites agree as dependent pairs. In particular the two
state graphs agree after the equality of the composite interpretations. -/
theorem compose_assoc {W : J} (w : L R W)
    (p : Graph F e R x y) (q : Graph F e R y z) (r : Graph F e R z w) :
    compose F e R (compose F e R p q) r = compose F e R p (compose F e R q r) := by
  apply (assemblyEquiv F e R x w).injective
  rw [assemblyEquiv_comp, assemblyEquiv_comp, assemblyEquiv_comp, assemblyEquiv_comp, Category.assoc]

end Total

end SHIGURE.Reconstruction.EquivalenceFamily
