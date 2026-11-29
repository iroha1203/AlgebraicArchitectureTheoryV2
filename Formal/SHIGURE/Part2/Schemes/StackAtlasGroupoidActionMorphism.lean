import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoidAction
import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoidActionMaps

/-! # Equivariant maps from the original groupoid descent module -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open StackGeometry.AtlasGroupoid
open scoped Pseudofunctor.StrongTrans
universe u
/-- The pseudofunctor of quasi-coherent scheme modules supplies the coefficient fibers and their pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

namespace StackAtlasGroupoidAction

/-- Transporting the source object and its comparison along an equality transports the equivariance square by precomposing the source map. -/
private theorem transport_square {C D : Type*} [Category C] [Category D]
    (S T : C ⥤ D) {N M Z : C} (e : N = M)
    (φ : S.obj N ⟶ T.obj N) (θ : S.obj M ⟶ T.obj M) (ψ : S.obj Z ⟶ T.obj Z)
    (hφ : HEq φ θ) (m : M ⟶ Z) (hm : S.map m ≫ ψ = θ ≫ T.map m) :
    S.map (eqToHom e ≫ m) ≫ ψ = φ ≫ T.map (eqToHom e ≫ m) := by
  subst M
  have h : φ = θ := eq_of_heq hφ
  subst θ
  simpa only [eqToHom_refl, Category.id_comp] using hm

/-- Precomposing a map with transport along a self-equality leaves the map unchanged. -/
private theorem transport_map_self {C : Type*} [Category C] {M N : C}
    (e : M = M) (m : M ⟶ N) : eqToHom e ≫ m = m := by
  have he : e = rfl := Subsingleton.elim _ _
  rw [he, eqToHom_refl, Category.id_comp]

variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}} {x : StackGeometry.Fiber F X}
    (R : Representation F x)

/-- Pulling the comparison along the classifier of the universal relation arrow recovers its original forward map. -/
private theorem universal_pullback_hom {P : StackGeometry.SchemePF.{u}}
    (N : P.obj (.mk (op X)))
    (ψ : (P.map (source R).op.toLoc).toFunctor.obj N ≅
      (P.map (target R).op.toLoc).toFunctor.obj N) :
    pullHom ψ.hom (classify R (source R) (target R) (universalIso R))
      (source R) (target R)
      (classify_source R _ _ _) (classify_target R _ _ _) = ψ.hom := by
  have h := pullIso_congr (F := P) (x := N) ψ (classify_universal_arrow R)
    (source R) (target R) (classify_source R _ _ _) (classify_target R _ _ _)
    (Category.id_comp _) (Category.id_comp _)
  have hh := congrArg Iso.hom h
  simp only [pullIso_hom] at hh
  exact hh.trans (pullHom_id ψ.hom)

/-- Transporting an equivariant coefficient map from an equal source module gives a morphism of atlas actions. -/
private def homFromModuleEquality (A B : StackAtlasModuleAction F x)
    (N : Q.obj (.mk (op X))) (e : A.module = N)
    (ψ : (Q.map (source R).op.toLoc).toFunctor.obj N ≅
      (Q.map (target R).op.toLoc).toFunctor.obj N)
    (he : HEq (A.hom (source R) (target R) (universalIso R).hom) ψ.hom)
    (m : N ⟶ B.module)
    (hm : (Q.map (source R).op.toLoc).toFunctor.map m ≫
        B.hom (source R) (target R) (universalIso R).hom =
      ψ.hom ≫ (Q.map (target R).op.toLoc).toFunctor.map m)
    (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y)) : StackAtlasModuleAction.Hom A B :=
  homOfGroupoidEquivariant (F := F) (x := x) R A B (eqToHom e ≫ m)
    (transport_square (Q.map (source R).op.toLoc).toFunctor
      (Q.map (target R).op.toLoc).toFunctor e
      (A.hom (source R) (target R) (universalIso R).hom) ψ.hom
      (B.hom (source R) (target R) (universalIso R).hom) he m hm) hF

variable (M : Q.obj (.mk (op X)))
    (θ : (Q.map (source R).op.toLoc).toFunctor.obj M ≅
      (Q.map (target R).op.toLoc).toFunctor.obj M)


variable (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    (hu : pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (unit R) (𝟙 X) (𝟙 X) (unit_source R) (unit_target R) = 𝟙 _)
    (hc : pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (pullback.fst (target R) (source R))
          (pullback.fst (target R) (source R) ≫ source R)
          (pullback.fst (target R) (source R) ≫ target R) rfl rfl ≫
        pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (pullback.snd (target R) (source R))
          (pullback.fst (target R) (source R) ≫ target R)
          (pullback.snd (target R) (source R) ≫ target R) pullback.condition.symm rfl =
      pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (composition R)
        (pullback.fst (target R) (source R) ≫ source R)
        (pullback.snd (target R) (source R) ≫ target R)
        (composition_source R) (composition_target R))

/-- The constructed action recovers the original relation comparison. -/
theorem ofDescent_universal_hom_heq :
    HEq ((ofDescent (F := F) (x := x) R M θ hF hu hc).hom
      (source R) (target R) (universalIso R).hom) θ.hom := by
  have h := ofDescent_hom (F := F) (x := x) R M θ hF hu hc
    (source R) (target R) (universalIso R)
  exact (heq_of_eq h).trans (heq_of_eq (universal_pullback_hom (P := Q) R M θ))

/-- An original source map equivariant on the single represented relation
gives a morphism of the action genuinely generated from its descent data. -/
def homOfEquivariant (B : StackAtlasModuleAction F x) (m : M ⟶ B.module)
    (hm : (Q.map (source R).op.toLoc).toFunctor.map m ≫
        B.hom (source R) (target R) (universalIso R).hom =
      θ.hom ≫ (Q.map (target R).op.toLoc).toFunctor.map m) :
    StackAtlasModuleAction.Hom (ofDescent (F := F) (x := x) R M θ hF hu hc) B :=
  homFromModuleEquality (F := F) (x := x) R
    (ofDescent (F := F) (x := x) R M θ hF hu hc) B M
    (ofDescent_module (F := F) (x := x) R M θ hF hu hc) θ
    (ofDescent_universal_hom_heq (F := F) (x := x) R M θ hF hu hc) m hm hF

/-- The source morphism is transported only by the constructed module equality. -/
theorem homOfEquivariant_hom_transport (B : StackAtlasModuleAction F x)
    (m : M ⟶ B.module) (hm) :
    (homOfEquivariant (F := F) (x := x) R M θ hF hu hc B m hm).hom =
      eqToHom (ofDescent_module (F := F) (x := x) R M θ hF hu hc) ≫ m := rfl

/-- On the original atlas the constructed morphism is the original map. -/
theorem homOfEquivariant_hom (B : StackAtlasModuleAction F x)
    (m : M ⟶ B.module) (hm) :
    (homOfEquivariant (F := F) (x := x) R M θ hF hu hc B m hm).hom = m := by
  exact (homOfEquivariant_hom_transport (F := F) (x := x) R M θ hF hu hc B m hm).trans
    (transport_map_self (C := Q.obj (.mk (op X))) (M := M)
      (ofDescent_module (F := F) (x := x) R M θ hF hu hc) m)

end StackAtlasGroupoidAction
end SHIGURE.SchemeDescent
