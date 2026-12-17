import Formal.SHIGURE.Part4.DeformationsObstructions.SquareCoordinate

/-! # The four coordinates of zero-cochains on the cycle -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

open CategoryTheory Opposite
variable (m : ℕ) [NeZero m]

/-- The initial vertex of the edge attached to a zero-simplex. -/
def start (s : Simplex (Fin 4) 0) : Point (overlap U s).val :=
  ⟨s 0,fun i => by rw [show i = 0 by omega]; exact Or.inl rfl⟩

/-- Read a zero-cochain at the four source vertices. -/
def vertices : Cochains (coeff m) 0 ≃+ (Fin 4 → ZMod m) where
  toFun b i := coord m (A := overlap U (point i)) (start (point i)) (b (point i))
  invFun a s := put m (overlap U s) (a (s 0))
  left_inv b := by
    funext s
    obtain ⟨i,rfl⟩ := point.surjective s
    apply (coord m (A := overlap U (point i)) (start (point i))).injective
    exact coord_put m (A := overlap U (point i)) _ _
  right_inv a := funext fun i => coord_put m (A := overlap U (point i)) _ _
  map_add' b c := funext fun i => map_add (coord m (A := overlap U (point i)) _) _ _

/-- Read a general zero-simplex without any special choice of its presentation. -/
theorem vertices_apply (b : Cochains (coeff m) 0) (s : Simplex (Fin 4) 0) :
    vertices m b (s 0) = coord m (A := overlap U s) (start s) (b s) := by
  obtain ⟨i,rfl⟩ := point.surjective s
  rfl

end SHIGURE.Rotation.Square
