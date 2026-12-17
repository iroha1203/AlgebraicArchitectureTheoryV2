import Formal.SHIGURE.Part4.Ariadne.TreeData

/-! # The two orders of assembling three leaves -/

namespace SHIGURE.Ariadne.Tree
open Forest

/-- Theorem 11.7, step 4 test input. Merge 0 and 1 before adding 2. -/
def leftTree : Forest (id : Fin 3 → Fin 3) (fun _ => ()) :=
  ((start id).parent (fun x => x == 2)).parent (fun _ => ())

/-- Alternative step 4 test on the same leaves. Merge 1 and 2 first. -/
def rightTree : Forest (id : Fin 3 → Fin 3) (fun _ => ()) :=
  ((start id).parent (fun x => x == 0)).parent (fun _ => ())

end SHIGURE.Ariadne.Tree
