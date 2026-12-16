import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDeclChart
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCoeffChart
import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveDiagonal
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeExample

/-! # Testing both unit equations on the partial constant of Section 10.1

## Implementation notes

Change only the source of each transition. The coefficient diagonal
uses the identity-pullback comparison. On the declaration diagonal
the original sorts detect the sign by faithfulness of the domain inclusion.
-/

noncomputable section
namespace SHIGURE.TensorGrid.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent TensorAxis
  TensorBridge TensorBridge.Example TensorMono.Example DeclarationContext.Selected
open TensorDecl.Example (presentation)
universe u v w t a b c d

section
open TensorDomains

/-- Negate the original line while fixing the domains of both nullary symbols. -/
private def sign : LinearArrow (model 0) (model 0) where
  base := ObjectProperty.homMk {
    onSort := fun _ => (-𝟙 line)
    preservesTotal := fun t => nomatch t.val
    preservesQuantity := fun q => nomatch q.val }
  onDomain _ := 𝟙 line
  comm d := by
    unfold model
    rw [ofDomains_inclusion]
    cases d <;> rfl
  preserves t := by
    unfold model
    rw [ofDomains_value]
    exact (Category.id_comp _).trans zero_comp.symm

/-- The sign is involutive. -/
private theorem sign_twice : extend sign ≫ extend sign = 𝟙 _ := by
  apply read_injective
  apply LinearArrow.ext
  apply ObjectProperty.hom_ext
  apply RealizationFamilies.SchemeTensorStructure.Hom.ext
  intro s
  change -𝟙 line ≫ (-𝟙 line) = 𝟙 line
  simp

/-- The global section one detects the nonidentity on the original carrier. -/
theorem sign_example : ∃ e : model 0 ≅ model 0, e.hom ≠ 𝟙 _ := by
  refine ⟨⟨extend sign, extend sign, sign_twice, sign_twice⟩, fun h => ?_⟩
  have n := congrArg (fun m => m.hom.hom.onSort (Sum.inl ⟨(),Set.mem_univ _⟩)) h
  change -𝟙 line = 𝟙 line at n
  let test := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom
  have bad := congrArg (fun m : line ⟶ line =>
    test (m.val.app (Opposite.op ⊤) (1 : Γ(Spec (CommRingCat.of ℤ), ⊤)))) n
  change test (-1) = test 1 at bad
  norm_num [test] at bad


end
open Transition

section
variable {B : Type u} [Category.{v} B] {D : Type w} [Category.{t} D]
  {U : Type a} [Category.{b} U] {T : Type c} [Category.{d} T] {p q : B ⥤ D}

/-- Change one end of the marked transition, keeping its charts. -/
private def twist (A : Data p q) (e : A.obj ≅ A.obj) : Data p q :=
  ⟨A.obj, p.mapIso e ≪≫ A.iso⟩

end

section
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- At each coefficient chart the declaration diagonal sees every original sort. -/
private theorem declSign {A : Data (grid C K).r
    (grid C K).s} (e : A.obj ≅ A.obj)
    (h : vertical C K A)
    (k : vertical C K (twist A e)) : e.hom = 𝟙 _ := by
  funext i a
  apply TensorAxis.hom_ext
  intro s
  have u := ((valid_iff_edges (S := C.X a) K _).mp (h a)).1 i s.val s.property
  have z := ((valid_iff_edges (S := C.X a) K _).mp (k a)).1 i s.val s.property
  change (e.hom i a).hom.hom.onSort (.inl s) ≫ edge K
    ((atChart C K a).obj A) i i s.val s.property s.property = _ at z
  rw [u] at z
  exact (Category.comp_id _).symm.trans z

/-- On the coefficient diagonal one must still cancel identity pullback. -/
private theorem coeffSign {A : Data (grid C K).p
    (grid C K).q} (e : A.obj ≅ A.obj)
    (h : horizontal C K A)
    (k : horizontal C K (twist A e)) : e.hom = 𝟙 _ := by
  funext i
  let B := (Family.atIndex (fun j : K.Index => TensorGrid.source C (K.piece j))
    (fun j : K.Index => TensorGrid.target C (K.piece j)) i).obj A
  exact DomainCover.Nerve.alter_eq_id (signature (K.piece i)) C B (Pi.isoApp e i) (h i) (k i)

end

section
variable {B : Type u} [Category.{v} B] {D : Type w} [Category.{t} D]
  {M : Type a} [Category.{b} M] {p q : B ⥤ D}

/-- A faithful checked comparison takes the given automorphism to a
nontrivial change of the local models, thus breaking the unit test. -/
private theorem contrastOfSign (P : ObjectProperty (Data p q))
    (F : M ⥤ P.FullSubcategory) [F.Faithful] {X : M} (e : X ≅ X) (h : e.hom ≠ 𝟙 _)
    (detect : ∀ {A : Data p q} (g : A.obj ≅ A.obj), P A → P (twist A g) → g.hom = 𝟙 _) :
    ∃ A B, A.obj = B.obj ∧ P A ∧ ¬ P B := by
  let A := (F.obj X).obj
  let g := (F ⋙ P.ι ⋙ Transition.forget p q).mapIso e
  refine ⟨A, twist A g, rfl, (F.obj X).property, fun k => h (F.map_injective ?_)⟩
  rw [F.map_id]
  apply ObjectProperty.hom_ext
  apply Transition.hom_ext
  exact detect (A := A) g (F.obj X).property k

end

variable (C : FppfCover.{0,v} (Spec (CommRingCat.of ℤ)))
  (K : DeclarationCover (DeclarationContext.full presentation))

/-- On the same partial tensor charts the standard coefficient comparison
passes, whereas insertion of the sign at the source fails. -/
theorem horizontal_contrast :
    let P := horizontal C K
    ∃ A B, A.obj = B.obj ∧ P A ∧ ¬ P B := by
  intro P
  let D := retainedContext (Spec (CommRingCat.of ℤ)) presentation
  let E := D.compare K ⋙ (D.valid K).ι ⋙ Transition.forget _ _ ⋙
    coeffChart C K
  letI := retained_equiv (Spec (CommRingCat.of ℤ)) K
  letI := coeffChart_equiv C K
  obtain ⟨e,h⟩ := sign_example
  exact contrastOfSign P E e h (coeffSign C K)

/-- The same sign breaks the other unit test, over any fppf cover and
any declaration cover of the original partial model. -/
theorem vertical_contrast :
    let P := vertical C K
    ∃ A B, A.obj = B.obj ∧ P A ∧ ¬ P B := by
  intro P
  let V := DeclarationContext.full presentation
  let F := signature V
  let E := DomainCover.Nerve.compare F C ⋙ (DomainCover.Nerve.coherent F C).ι ⋙
    Transition.forget _ _ ⋙ declChart C K
  letI := piece_equiv C V
  letI := declChart_equiv C K
  obtain ⟨e,h⟩ := sign_example
  exact contrastOfSign P E e h (declSign C K)

end SHIGURE.TensorGrid.Example
