import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisPair

/-! # Selecting an arbitrary direction in Theorem 10.6

## Implementation notes

The residual indices form a subtype, without an enumeration. We
retain the original object, and every projection of the given
isomorphism. The restriction of an arrow to either part of the
presentation uses the same map on local objects.
-/

noncomputable section
namespace SHIGURE.Transition.Residual
open CategoryTheory
universe w u v a b c d e f g h l m
variable {C : Type u} [Category.{v} C]
  {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {r s : ∀ i, C ⥤ E i}
  {J : ∀ i j : I, i ≠ j → Type g} [∀ i j ne, Category.{h} (J i j ne)]
  (V : ∀ i, ObjectProperty (Data (r i) (s i)))
  (W : ∀ i j ne, Face (r i) (s i) (r j) (s j) (J i j ne)) (i : I)

/-- A direction that has not been selected. -/
abbrev Rest (i : I) := { j : I // j ≠ i }

/-- Both mixed equations involving the chosen direction and another. -/
def incident (j : Rest i) : Face (r i) (s i) (r j.val) (s j.val)
    (J i j.val j.property.symm × J j.val i j.property) :=
  (W i j.val j.property.symm).incident (W j.val i j.property)

/-- Mixed faces between unselected directions. -/
def away (j k : Rest i) (ne : j ≠ k) :
    Face (r j.val) (s j.val) (r k.val) (s k.val)
      (J j.val k.val (fun e => ne (Subtype.ext e))) :=
  W j.val k.val _

/-- The same data presented with the selected direction first. -/
abbrev Separated :=
  (Face.combine (incident W i)).Checked (V i) (valid (fun j => V j.val) (away W i))

/-- The chosen transition and every remaining one give a single mixed datum. -/
def take (X : (valid V W).FullSubcategory) : Separated V W i := by
  let θ := Pi.isoApp X.obj.iso i
  let η := Pi.isoMk (fun j : Rest i => Pi.isoApp X.obj.iso j.val)
  refine ⟨⟨X.obj.obj, θ, η, ?_⟩, X.property.1 i,
    fun j => X.property.1 j.val, fun j k ne => X.property.2 j.val k.val
      (fun e => ne (Subtype.ext e))⟩
  apply (Face.mixed_iff (incident W i) (X := X.obj.obj) θ η).mpr
  intro j
  exact (Face.incident_iff _ _ _ _).mpr
    ⟨X.property.2 i j.val j.property.symm, X.property.2 j.val i j.property⟩

/-- Select a direction without changing the underlying maps. -/
def select : (valid V W).FullSubcategory ⥤ Separated V W i where
  obj := take V W i
  map f := ObjectProperty.homMk ⟨f.hom.app, congrFun f.hom.comm i,
    funext fun j => congrFun f.hom.comm j.val⟩

end SHIGURE.Transition.Residual
