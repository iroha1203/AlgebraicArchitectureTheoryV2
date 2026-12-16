import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveData
import Mathlib.CategoryTheory.Equivalence

/-! # Coefficient descent of sheaf structures in Definitions 10.2 and 10.4

## Implementation notes

We assemble the original squares on the fiber products into one equality
in the product category. Evaluating it at an ordered pair recovers each
square of structure maps. Choosing preimages via an abstract quasi-inverse
would hide the local maps needed in the mixed square of Theorem 10.6.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory
universe u
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) (sig : Signature.{u})

/-- Present the sheaf descent data of Definition 10.2 as the coefficient
transition of Definition 10.4, retaining every compatible family of maps. -/
def encode : Data C sig ⥤ (valid C sig).FullSubcategory where
  obj := pack
  map f := ObjectProperty.homMk ⟨f.app, by
    funext a
    exact f.comm a.1 a.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The local object of `encode` is the original relative Zariski structure. -/
theorem encode_obj (A : Data C sig) (i : C.I₀) :
    ((encode C sig).obj A).obj.obj i = A.chart i := rfl

/-- The transition of `encode` at an ordered pair goes from the first
restriction to the second, as in the sheaf data of Definition 10.2. -/
theorem encode_edge (A : Data C sig) (i j : C.I₀) :
    Pi.isoApp ((encode C sig).obj A).obj.iso (i, j) = A.transition i j := rfl

/-- Each chart component of `encode` is the given structure map. -/
theorem encode_map {A B : Data C sig} (f : A ⟶ B) (i : C.I₀) :
    ((encode C sig).map f).hom.app i = f.app i := rfl

/-- Invert `encode` on hom sets by evaluating the transition square on
every fiber product of the open cover in Definition 10.2. -/
def fullyFaithfulEncode : (encode C sig).FullyFaithful where
  preimage g := ⟨g.hom.app, fun i j => congrFun g.hom.comm (i, j)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The inverse on morphisms of `encode` restores each local map. -/
theorem preimage_app {A B : Data C sig}
    (g : (encode C sig).obj A ⟶ (encode C sig).obj B) (i : C.I₀) :
    ((fullyFaithfulEncode C sig).preimage g).app i = g.hom.app i := rfl

/-- For any open cover and signature, the coefficient transition category
of Definition 10.4 presents the entire sheaf descent category of Definition 10.2. -/
theorem encode_isEquivalence : (encode C sig).IsEquivalence where
  faithful := (fullyFaithfulEncode C sig).faithful
  full := (fullyFaithfulEncode C sig).full
  essSurj := (encode C sig).essSurj_of_surj fun A => ⟨unpack A, pack_unpack A⟩

end SHIGURE.SheafCover.Nerve
