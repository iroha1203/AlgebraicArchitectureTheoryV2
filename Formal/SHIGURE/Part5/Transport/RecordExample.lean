import Formal.SHIGURE.Part5.Transport.RecordWitness
import Formal.SHIGURE.Part5.Transport.RecordComparison
import Formal.SHIGURE.Part5.Transport.ModeIntegerTest

/-!
# 系14.5a・命題14.6　整数の観測値を証人とする操作記録

## Implementation notes

入力 1 の量を指定した実現を取り、初期の表示値 1 を記録に加える。
値を反転する底射と値を消す底射を区別し、元の零線形写像が
証人を保つ場合だけ記録の比較射として因子分解されることを検査する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 観測値に実際の底射を適用する。 -/
def number : Index ⥤ Type where
  obj _ := ℤ
  map f := asHom (show ℤ → ℤ from f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 一頂点の図式に値を記録する。 -/
abbrev numbers := Witnesses.points (Diagram.projection row.projection (Discrete Unit) ⋙ number)

/-- 量の指定入力 1 とその表示値 1。 -/
def source : numbers.Elements :=
  ⟨⟨index,(CategoryTheory.Functor.const _).obj ⟨reading,rfl⟩⟩,(1 : ℤ)⟩

/-- 零写像の像である入力 0 と比較する証人。 -/
def destination (y : ℤ) : numbers.Elements :=
  ⟨⟨index,(CategoryTheory.Functor.const _).obj ⟨zeroReading,rfl⟩⟩,y⟩

/-- 零写像に伴って証人も消す記録の射。 -/
def zeroRecord : source ⟶ destination 0 :=
  ⟨⟨zero, { app := fun _ => zeroMap
            naturality := fun _ _ _ => (Category.id_comp zeroMap).trans
              (Category.comp_id zeroMap).symm },
      fun _ => IsHomLift.of_fac' _ _ _ rfl rfl (by simp; rfl)⟩, rfl⟩

/-- 標準射で証人は反転し、零射の上で証人を 1 のままにすることはできない。 -/
theorem witness_test :
    (Record.move source (row.standard sign)).snd = (-1 : ℤ) ∧
    ¬ ∃ k : source ⟶ destination 1, (Record.projection numbers).map k = zero := by
  refine ⟨rfl,?_⟩
  rintro ⟨k,h⟩
  have eq := k.property
  change number.map ((Record.projection numbers).map k) (1 : ℤ) = (1 : ℤ) at eq
  rw [h] at eq
  exact Int.one_ne_zero eq.symm

/-- 証人を実際に運んだ零射には、標準射を経由する因子が一意に存在する。 -/
theorem record_factor :
    ∃! k : Record.move source (row.standard sign) ⟶ destination 0,
      (Record.projection numbers).map k = zero ∧
      (Record.standard source (row.standard sign)).hom ≫ k = zeroRecord ∧
      k.val = (source.fst.standard (row.standard sign)).inv ≫ zeroRecord.val :=
  Record.factor source (row.standard sign) zeroRecord zero rfl

/-- 二度の符号反転を直接の輸送と比較すると標準射が一致する。 -/
theorem twice_sign :
    let X := source.fst.data.obj (Discrete.mk ())
    let F := row.standard sign
    let H := row.standard (sign ≪≫ sign)
    (F.iso X).hom ≫ (F.iso (F.obj X)).hom ≫ ((F.comparison F H).hom.app X).val =
      (H.iso X).hom :=
  (row.standard sign).comparison_comm _ _ _

end SHIGURE.Transport.Exact.Integer
