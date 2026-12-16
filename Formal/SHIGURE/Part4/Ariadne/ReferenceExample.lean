import Formal.SHIGURE.Part4.Ariadne.ReferenceFaces
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Mathlib.CategoryTheory.SingleObj

/-! # Arbitrary face comparisons on the parallel edges of Setting 11.1

## Implementation notes

The constant projection from the one-object category of an abelian
group kills every loop. The identity functor at the next level leaves
this kernel intact. Both named edges act by the identity, isolating
the contribution of the actual face comparison to (11.2). Varying
that comparison realizes every group element on the same presentation.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory
universe u
variable (G : Type u) [CommGroup G] {x y : Quiver.SingleObj Bool}

/-- The first projection of the tower forgets all loop labels. -/
def p : SingleObj G ⥤ SingleObj G := (Functor.const _).obj (SingleObj.star G)

/-- The two original edges, their core reselections and their reference
lifts in Setting 11.1 are all identities. -/
def selection : Selection (p G) (𝟭 _) (fun _ : Quiver.SingleObj Bool => SingleObj.star G) where
  original _ := 𝟙 (SingleObj.star G)
  strong _ := Strong.iso _ (Iso.refl (SingleObj.star G))
  projected _ := Strong.iso _ (Iso.refl (SingleObj.star G))
  core _ := 1
  lift _ := 1
  over _ := map_one _
  comm _ := ⟨⟨fun a b => arrow_injective (@mul_comm G _ (arrow a) (arrow b))⟩⟩

/-- The reference lift leaves each original operation unchanged. -/
theorem base_eq_id (e : Edge (Quiver.SingleObj Bool)) :
    (selection G).base e = 𝟙 (SingleObj.star G) :=
  Category.id_comp (𝟙 (SingleObj.star G))

/-- The two distinct paths of the face and all rewrite contexts act
trivially on the single object. -/
theorem path_eq_id (a : Quiver.Path x y) :
    (selection G).path a = 𝟙 (SingleObj.star G) := by
  induction a with
  | nil => rfl
  | @cons y z a e ih =>
    change (selection G).path a ≫ (selection G).base ⟨y, z, e⟩ = _
    rw [ih, base_eq_id, Category.id_comp]

/-- Uniqueness in (11.1) computes transport on the entire projection kernel. -/
theorem rho_eq_self (a : Quiver.Path x y) (b : (selection G).A x) :
    (selection G).rho a b = b := by
  symm
  apply (selection G).rho_unique a b
  rw [path_eq_id, Category.id_comp, Category.comp_id]

/-- In particular both edge transports satisfy the additional bijectivity
hypothesis of Setting 11.1. -/
theorem edge_bijective (e : Edge (Quiver.SingleObj Bool)) :
    Function.Bijective ((selection G).edgeRho e) := by
  have h : ⇑((selection G).edgeRho e) = id := funext (rho_eq_self G e.2.2.toPath)
  rw [h]
  exact Function.bijective_id

variable {G}

/-- Write an actual loop in the additive coordinates of the kernel in (11.1). -/
def coordinate (x : Quiver.SingleObj Bool) (g : G) : (selection G).A x :=
  ((selection G).coordinates x).symm (Additive.ofMul
    ⟨⟨g, (g⁻¹ : G), inv_mul_cancel g, mul_inv_cancel g⟩, Aut.ext rfl⟩)

/-- The coordinate acts by its original group element in the upper category. -/
theorem act_coordinate (x : Quiver.SingleObj Bool) (g : G) :
    (selection G).act (coordinate x g) = g := rfl

/-- Specify the comparison at the face of the finite presentation.
Commutativity of the group supplies the centralization in Setting 11.1. -/
def frame (g : G) : Frame CellExample.cells (selection G) where
  bijective := edge_bijective G
  compare f := (selection G).iota (coordinate (CellExample.cells.tgt f) g)
  aligns _ := rfl
  central _ a := @mul_comm G _ g ((selection G).act a)

/-- The specified comparison in (11.2) has the chosen arrow even though
both sides of the face act trivially. -/
theorem compare_arrow (g : G) (f : CellExample.cells.F) :
    arrow ((frame g).compare f) = g := rfl

end SHIGURE.Ariadne.ReferenceExample
