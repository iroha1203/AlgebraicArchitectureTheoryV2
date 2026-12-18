import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPack
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLift

/-! # Coefficient arithmetic for Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]
variable {k}

/-- Addition is coefficientwise in two variables. -/
theorem pack₂_add (a b c d i j l m : k) :
    pack₂ a b c d + pack₂ i j l m = pack₂ (a+i) (b+j) (c+l) (d+m) := rfl

/-- Addition is coefficientwise in three variables. -/
theorem pack₃_add (a b c d e f g h i j l m n p q r : k) :
    pack₃ a b c d e f g h + pack₃ i j l m n p q r =
    pack₃ (a+i) (b+j) (c+l) (d+m) (e+n) (f+p) (g+q) (h+r) := rfl

/-- Only the constant coefficient comes from the base. -/
theorem pair_constant (a : k) : algebraMap k (Pair k) a = pack₂ a 0 0 0 := rfl

/-- The same inclusion after adjoining the third parameter. -/
theorem triple_constant (a : k) :
    algebraMap k (Triple k) a = pack₃ a 0 0 0 0 0 0 0 := rfl

/-- For st, the contributions from the two distinct first-order terms both persist. -/
theorem pack₂_mul (a b c d i j l m : k) :
    pack₂ a b c d * pack₂ i j l m =
      pack₂ (a*i) (a*j+b*i) (a*l+c*i) ((a*m+b*l)+(c*j+d*i)) := rfl

/-- Separating the terms with and without ε₃ gives eight contributions in top degree. -/
theorem pack₃_mul (a b c d e f g h i j l m n p q r : k) :
    pack₃ a b c d e f g h * pack₃ i j l m n p q r =
      pack₃ (a*i) (a*j+b*i) (a*l+c*i) (a*m+d*i) ((a*n+b*l)+(c*j+e*i))
        ((a*p+b*m)+(d*j+f*i)) ((a*q+c*m)+(d*l+g*i))
        (((a*r+b*q)+(c*p+e*m))+((d*n+f*l)+(g*j+h*i))) := rfl

end SHIGURE.Mixed
