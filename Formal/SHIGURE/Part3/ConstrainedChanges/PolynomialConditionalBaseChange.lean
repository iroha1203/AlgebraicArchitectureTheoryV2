import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialSingleCoefficientPoint

/-! # External minimal base change of the original family comparison

Only the original comparison and ordinary test functor are inputs. The
component functors and naturality cells are retained verbatim. Unit and
composition use the original comparison laws and the test functor laws.
The actual R-algebra specialization restricts the accepted G3 producer once;
no completed native family, fixed family, or new coherence is a material input.
-/

universe a ha b hb c hc d hd u
noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor

/-- Restrict the same comparison along an ordinary base functor, preserving
its full component functors and original naturality isomorphisms. -/
def FamilyComparison.baseReindex
    {A : Type a} [Category.{ha} A]
    {B : Type b} [Category.{hb} B]
    {F G : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
    (T : A ⥤ B) (H : FamilyComparison F G) :
    FamilyComparison (T.toPseudoFunctor.comp F) (T.toPseudoFunctor.comp G) := by
  have transport {a b : B} (f g : a ⟶ b) (same : f = g)
      (x : F.obj ⟨a⟩) :
      (H.naturality f).hom.app x ≫
          eqToHom (congrArg (fun k : a ⟶ b => (G.map k.toLoc).toFunctor.obj
            ((H.app a).obj x)) same) =
        (H.app b).map (eqToHom (congrArg
          (fun k : a ⟶ b => (F.map k.toLoc).toFunctor.obj x) same)) ≫
            (H.naturality g).hom.app x := by
    cases same
    simp
  refine { app := fun a => H.app (T.obj a)
           naturality := fun f => H.naturality (T.map f)
           unit := ?_
           composition := ?_ }
  · intro a x
    have same := T.map_id a
    have joined :
        (H.naturality (T.map (𝟙 a))).hom.app x ≫
            eqToHom (congrArg (fun k : T.obj a ⟶ T.obj a => (G.map k.toLoc).toFunctor.obj
              ((H.app (T.obj a)).obj x)) same) ≫
            (Cat.Hom.toNatIso (G.mapId ⟨T.obj a⟩)).hom.app
              ((H.app (T.obj a)).obj x) =
          (H.app (T.obj a)).map (eqToHom (congrArg
            (fun k : T.obj a ⟶ T.obj a => (F.map k.toLoc).toFunctor.obj x) same)) ≫
            (H.app (T.obj a)).map
              ((Cat.Hom.toNatIso (F.mapId ⟨T.obj a⟩)).hom.app x) := by
      rw [← Category.assoc,
        transport (T.map (𝟙 a)) (𝟙 (T.obj a)) same x]
      simpa only [Category.assoc] using congrArg
        (fun z => (H.app (T.obj a)).map (eqToHom (congrArg
          (fun k : T.obj a ⟶ T.obj a => (F.map k.toLoc).toFunctor.obj x) same)) ≫ z)
        (H.unit (T.obj a) x)
    simpa [Pseudofunctor.comp_mapId, Functor.toPseudoFunctor_mapId,
      PrelaxFunctor.map₂Iso_eqToIso, Cat.Hom.toNatIso, Category.assoc] using joined
  · intro a b c f g x
    have same := T.map_comp f g
    have joined :
        (H.naturality (T.map (f ≫ g))).hom.app x ≫
            eqToHom (congrArg (fun k : T.obj a ⟶ T.obj c => (G.map k.toLoc).toFunctor.obj
              ((H.app (T.obj a)).obj x)) same) ≫
            (Cat.Hom.toNatIso
              (G.mapComp (T.map f).toLoc (T.map g).toLoc)).hom.app
                ((H.app (T.obj a)).obj x) =
          (H.app (T.obj c)).map (eqToHom (congrArg
            (fun k : T.obj a ⟶ T.obj c => (F.map k.toLoc).toFunctor.obj x) same)) ≫
            ((H.app (T.obj c)).map
                ((Cat.Hom.toNatIso
                  (F.mapComp (T.map f).toLoc (T.map g).toLoc)).hom.app x) ≫
              (H.naturality (T.map g)).hom.app
                ((F.map (T.map f).toLoc).toFunctor.obj x) ≫
              (G.map (T.map g).toLoc).toFunctor.map
                ((H.naturality (T.map f)).hom.app x)) := by
      rw [← Category.assoc,
        transport (T.map (f ≫ g)) (T.map f ≫ T.map g) same x]
      simpa only [Category.assoc] using congrArg
        (fun z => (H.app (T.obj c)).map (eqToHom (congrArg
          (fun k : T.obj a ⟶ T.obj c => (F.map k.toLoc).toFunctor.obj x) same)) ≫ z)
        (H.composition (T.map f) (T.map g) x)
    simpa [Pseudofunctor.comp_mapComp, Functor.toPseudoFunctor_mapComp,
      PrelaxFunctor.map₂Iso_eqToIso, Cat.Hom.toNatIso, Category.assoc] using joined

namespace NativeDecoratedTransport

open SHIGURE.PolynomialRealizations

variable {K₀ : Type d} [Category.{hd} K₀]
  (D : SetTheory.ChosenInterpretations.{u} K₀)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (R : Type u) [CommRing R]

/-- Restrict the original whole polynomial comparison to the original
R-algebras. All native state actions and coefficient/context cells are those
of the accepted scheme-family producer at the same Spec test arrows. -/
def polynomialAlgebraContextComparison :
    FamilyComparison
      (PolynomialCoefficientPoints.algebraFamily D V R)
      (PolynomialCoefficientPoints.algebraFamily D U R) :=
  FamilyComparison.baseReindex (PolynomialCoefficientPoints.algebraSpecTests R)
    (polynomialContextJointComparison D inside)

end NativeDecoratedTransport
end SHIGURE.ConstrainedChanges
