import Formal.SHIGURE.Part2.StackQuantities.AlgebraModuleOnStack
import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraOnStack
import Formal.SHIGURE.Part2.Schemes.SymmetricAlgebraAffinePullback

/-! # Comparing the actual symmetric-algebra module families

The symmetric algebra reconstructed on the stack and the native symmetric
algebra of its module family have the same underlying module transitions.
The comparison uses their original reconstruction isomorphisms and adjunctions.

## Implementation notes

Naturality of adjunction mates is proved with ordinary algebra and module
objects first. The stack family is then substituted using its proved symmetric
transition formula. No residual ideal or source comparison is an input.
-/

namespace SHIGURE.StackQuantities.SymmetricAlgebraModuleComparisons
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
noncomputable section
universe u

/-- An isomorphism-conjugacy formula gives the original commuting square. -/
private theorem transported_square {K L : Type*} [Category* K] [Category* L]
    (G : L ⥤ K) {A A' : K} {B B' : L} (φ : A ≅ A') (ψ : B ≅ B')
    (a : A ⟶ G.obj B) (b : A' ⟶ G.obj B')
    (h : a = φ.hom ≫ b ≫ G.map ψ.inv) : a ≫ G.map ψ.hom = φ.hom ≫ b := by
  calc
    a ≫ G.map ψ.hom = (φ.hom ≫ b ≫ G.map ψ.inv) ≫ G.map ψ.hom :=
      congrArg (· ≫ G.map ψ.hom) h
    _ = φ.hom ≫ b := by
      simp only [Category.assoc, ← G.map_comp, ψ.inv_hom_id, G.map_id, Category.comp_id]

/-- An ordinary algebra square induces the corresponding module-adjoint square. -/
private theorem underlying_mate_square {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A A' : Under X.sheaf} {B B' : Under Y.sheaf}
    (φ : A ⟶ A') (ψ : B ⟶ B')
    (a : A ⟶ (pushforwardAlgebra f).obj B) (a' : A' ⟶ (pushforwardAlgebra f).obj B')
    (m : (Scheme.Modules.pullback f).obj (algebraUnderlyingModule A) ⟶ algebraUnderlyingModule B)
    (m' : (Scheme.Modules.pullback f).obj (algebraUnderlyingModule A') ⟶ algebraUnderlyingModule B')
    (hm : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m =
      algebraUnderlyingDirectImageMap f a)
    (hm' : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m' =
      algebraUnderlyingDirectImageMap f a')
    (square : a ≫ (pushforwardAlgebra f).map ψ = φ ≫ a') :
    (Scheme.Modules.pullback f).map ((algebraUnderlyingFunctor X).map φ) ≫ m' =
      m ≫ (algebraUnderlyingFunctor Y).map ψ := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  calc
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map ((algebraUnderlyingFunctor X).map φ) ≫ m') =
        (algebraUnderlyingFunctor X).map φ ≫
          (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m' :=
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left _ _
    _ = (algebraUnderlyingFunctor X).map φ ≫ algebraUnderlyingDirectImageMap f a' :=
      congrArg ((algebraUnderlyingFunctor X).map φ ≫ ·) hm'
    _ = algebraUnderlyingDirectImageMap f (φ ≫ a') :=
      algebraUnderlyingDirectImageMap_comp_left f φ a'
    _ = algebraUnderlyingDirectImageMap f (a ≫ (pushforwardAlgebra f).map ψ) :=
      congrArg (algebraUnderlyingDirectImageMap f) square.symm
    _ = algebraUnderlyingDirectImageMap f a ≫
          (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map ψ) :=
      algebraUnderlyingDirectImageMap_comp_right f a ψ
    _ = (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m ≫
          (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map ψ) :=
      congrArg (· ≫ (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map ψ)) hm.symm
    _ = (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (m ≫ (algebraUnderlyingFunctor Y).map ψ) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_right _ _).symm

/-- The native symmetric-algebra module comparison has the original generated
symmetric transition as its adjoint. This uses the canonical underlying-algebra mate. -/
theorem nativeTransition_homEquiv {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (qc : IsQuasiCoherentModule M) {N : Y.Modules}
    (g : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso g] :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (SymmetricAlgebraAffinePullback.underlyingModuleIso f M qc (asIso g)).hom =
      algebraUnderlyingDirectImageMap f
        (SymmetricAlgebraSheaf.directImageMap f
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N g)) := by
  let p := SymmetricAlgebraSheaf.pullbackMap f g
  have isoHom : (SymmetricAlgebraAffinePullback.algebraIso f M (asIso g)).hom = p :=
    SymmetricAlgebraAffinePullback.algebraIso_hom f M (asIso g)
  have original : (SymmetricAlgebraAffinePullback.underlyingModuleIso f M qc (asIso g)).hom =
      pullbackAlgebraUnderlyingMap f (SymmetricAlgebraSheaf.algebra M) ≫
        (algebraUnderlyingFunctor Y).map p :=
    (SymmetricAlgebraAffinePullback.underlyingModuleIso_hom f M qc (asIso g)).trans
      (congrArg (fun a => pullbackAlgebraUnderlyingMap f (SymmetricAlgebraSheaf.algebra M) ≫
        (algebraUnderlyingFunctor Y).map a) isoHom)
  calc
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (SymmetricAlgebraAffinePullback.underlyingModuleIso f M qc (asIso g)).hom =
        (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (pullbackAlgebraUnderlyingMap f (SymmetricAlgebraSheaf.algebra M) ≫
            (algebraUnderlyingFunctor Y).map p) :=
      congrArg ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) original
    _ = (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (pullbackAlgebraUnderlyingMap f (SymmetricAlgebraSheaf.algebra M)) ≫
        (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map p) :=
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_right _ _
    _ = algebraUnderlyingDirectImageMap f
          ((pullbackAlgebraAdjunction f).unit.app (SymmetricAlgebraSheaf.algebra M)) ≫
        (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map p) :=
      congrArg (· ≫ (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map p))
        (pullbackAlgebraUnderlyingMap_homEquiv f (SymmetricAlgebraSheaf.algebra M))
    _ = algebraUnderlyingDirectImageMap f
        ((pullbackAlgebraAdjunction f).unit.app (SymmetricAlgebraSheaf.algebra M) ≫
          (pushforwardAlgebra f).map p) :=
      (algebraUnderlyingDirectImageMap_comp_right f _ p).symm
    _ = algebraUnderlyingDirectImageMap f
        ((pullbackAlgebraAdjunction f).homEquiv _ _ p) :=
      congrArg (algebraUnderlyingDirectImageMap f)
        ((pullbackAlgebraAdjunction f).homEquiv_unit _ _ p).symm
    _ = algebraUnderlyingDirectImageMap f
        (SymmetricAlgebraSheaf.directImageMap f
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N g)) :=
      congrArg (algebraUnderlyingDirectImageMap f) (SymmetricAlgebraSheaf.pullbackMap_homEquiv f g)

end
end SHIGURE.StackQuantities.SymmetricAlgebraModuleComparisons

namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
noncomputable section
universe u
variable {F : StackGeometry.SchemePF.{u}}

/-- Theorem 6.10: the actual reconstructed symmetric algebra and the native symmetric
algebra of a Cartesian coherent QC module family have the same underlying
module pullback transition, under their original reconstruction isomorphisms. -/
theorem ModuleOnStackData.symmetricAlgebra_module_transition (Q : ModuleOnStackData F)
    (hQC : Q.IsQuasiCoherent) (hCart : Q.IsCartesian) (hCoh : Q.IsCoherent)
    {S T : CoGrothendieck F} (f : S ⟶ T) :
    letI : IsIso (Q.transition f) := hCart f
    (Scheme.Modules.pullback f.base).map ((algebraUnderlyingFunctor T.base).map
        (Q.symmetricAlgebra_sheafIso hQC hCart hCoh T).hom) ≫
      (SymmetricAlgebraAffinePullback.underlyingModuleIso f.base (Q.module T) (hQC T)
        (asIso (Q.transition f))).hom =
      (algebraModuleOnStack (Q.symmetricAlgebra hQC hCart hCoh)).transition f ≫
        (algebraUnderlyingFunctor S.base).map (Q.symmetricAlgebra_sheafIso hQC hCart hCoh S).hom := by
  letI : IsIso (Q.transition f) := hCart f
  let C := Q.symmetricAlgebra hQC hCart hCoh
  let φ := Q.symmetricAlgebra_sheafIso hQC hCart hCoh T
  let ψ := Q.symmetricAlgebra_sheafIso hQC hCart hCoh S
  have square : C.transition f ≫ (pushforwardAlgebra f.base).map ψ.hom =
      φ.hom ≫ Q.symmetricTransition f :=
    SymmetricAlgebraModuleComparisons.transported_square (pushforwardAlgebra f.base) φ ψ
      (C.transition f) (Q.symmetricTransition f) (Q.symmetricAlgebra_transition hQC hCart hCoh f)
  exact SymmetricAlgebraModuleComparisons.underlying_mate_square f.base φ.hom ψ.hom
    (C.transition f) (Q.symmetricTransition f) ((algebraModuleOnStack C).transition f)
    (SymmetricAlgebraAffinePullback.underlyingModuleIso f.base (Q.module T) (hQC T)
      (asIso (Q.transition f))).hom
    (algebraModuleOnStack_transition_homEquiv C f)
    (SymmetricAlgebraModuleComparisons.nativeTransition_homEquiv f.base (Q.module T) (hQC T) (Q.transition f))
    square

end
end SHIGURE.StackQuantities
