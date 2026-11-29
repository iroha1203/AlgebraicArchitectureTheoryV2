import Formal.SHIGURE.Part2.Quotient.StackGeometry

/-! # Public naturality of the actual 2-Yoneda scheme point

This interface retains the original strong-transformation comparison so
consumers can compose universal scheme points without expanding their
native pseudofunctor values.
-/

noncomputable section
namespace SHIGURE.StackGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
attribute [local instance] uliftCategory
universe u

/-- Arrows in the lifted discrete representation retain their uniqueness. -/
private instance liftedDiscrete_hom_subsingleton {A : Type u}
    (a b : ULift.{u+1} (Discrete A)) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (a.down ⟶ b.down))

/-- The uniqueness statement also applies before reducing represented fiber aliases. -/
private theorem liftedDiscreteHomExt {A : Type u}
    {a b : ULift.{u+1} (Discrete A)} (f g : a ⟶ b) : f = g :=
  Subsingleton.elim _ _

/-- Componentwise isomorphisms on a lifted discrete source are automatically natural. -/
def liftedDiscreteNatIso {A : Type u} {C : Type*} [Category C]
    {F G : ULift.{u+1} (Discrete A) ⥤ C}
    (e : ∀ a, F.obj a ≅ G.obj a) : F ≅ G :=
  NatIso.ofComponents e (by
    intro a b f
    have hab : a = b := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom f))
    subst b
    have hf : f = 𝟙 a := Subsingleton.elim _ _
    subst f
    simp)

/-- The 2-Yoneda test map is compatible with every strong transformation. -/
def schemePointCompIso {F G : SchemePF.{u}} (f : F.StrongTrans G)
    {T : Scheme.{u}} (x : Fiber F T) :
    TransIso (Pseudofunctor.StrongTrans.vcomp (schemePoint F x) f)
      (schemePoint G ((f.app (.mk (op T))).toFunctor.obj x)) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (liftedDiscreteNatIso (fun h =>
      (Cat.Hom.toNatIso (f.naturality h.down.as.op.toLoc)).app x))) (by
        intro a b k
        apply Cat.Hom₂.ext
        apply CategoryTheory.NatTrans.ext
        funext h
        have hn := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
          (f.naturality_comp h.down.as.op.toLoc k)) x
        simpa [-Pseudofunctor.StrongTrans.naturality_comp,
          liftedDiscreteNatIso] using hn)

/-- A scheme point of a represented scheme is its original morphism of schemes. -/
def representedSchemePointIso {X T : Scheme.{u}} (f : T ⟶ X) :
    TransIso (schemePoint (representedScheme X) ⟨⟨f⟩⟩) (representedSchemeMap f) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (liftedDiscreteNatIso (fun _ => Iso.refl _))) (by
      intro a b k
      apply Cat.Hom₂.ext
      apply CategoryTheory.NatTrans.ext
      funext h
      exact liftedDiscreteHomExt _ _)

end SHIGURE.StackGeometry
