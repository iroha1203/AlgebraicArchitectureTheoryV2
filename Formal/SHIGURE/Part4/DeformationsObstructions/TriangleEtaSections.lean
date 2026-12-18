import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleEtaValues

/-! # The locally constant coefficient functions (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite

/-- Locally constant functions take values in the ideal after multiplication by η. -/
def multiples (A : Opens Point) :
    (sections (ZMod 2)).obj (op A) →+ ((law eta).generated J).atObj (op A) where
  toFun f := ⟨post basis f,(generated_iff eta _).mpr fun x =>
    (etaIdealEquiv (eval x f)).property⟩
  map_zero' := Subtype.ext (ext fun _ => map_zero basis)
  map_add' f g := Subtype.ext (ext fun x => map_add basis (eval x f) (eval x g))

/-- Every section is obtained for a unique locally constant coefficient function. -/
theorem multiples_bijective (A : Opens Point) : Function.Bijective (multiples A) := by
  constructor
  · intro f g h
    exact ext fun x => basis_injective (congrArg (fun z => eval x z.val) h)
  · intro y
    exact ⟨post coefficient y.val,Subtype.ext (ext fun x =>
      recover ((generated_iff eta y.val).mp y.property x))⟩

/-- The conormal sheaf on every open, in the basis η. -/
def line (A : Opens Point) : (sections (ZMod 2)).obj (op A) ≃+ (normal eta).obj (op A) :=
  (AddEquiv.ofBijective _ (multiples_bijective A)).trans (etaNormal A)

/-- The coordinates commute with all restrictions. -/
theorem line_map {A B : Opens Point} (i : B ⟶ A) (f : (sections (ZMod 2)).obj (op A)) :
    (normal eta).map i.op (line A f) = line B ((sections (ZMod 2)).map i.op f) :=
  send_map eta i.op (multiples A f)

end SHIGURE.Triangle
