import HigherReconstruction.DiagonalBRTVOriginalTableHCompLinear31
import HigherReconstruction.DiagonalEnhancementHom

/-! The algebraic graded H* of the actual same table, viewed as a
zero-differential table solely to use the common direct-sum Cat
constructor. This is NOT a formality assertion or a dg comparison
from the original table to H*: all spaces are the actual quotients
and m is the original degreewise composition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

def actualTableHOnlyCochain31 (X Y : S) : DiagonalTower.Cochain.{u,u} k where
  X := T.Hom X Y
  group _ := inferInstance
  module _ := inferInstance
  d _ := 0
  dd _ _ := rfl

def actualTableHOnly31 : Table.{u,u,v} k S where
  hom := actualTableHOnlyCochain31 T
  id := T.ident
  m := actualTableHCompLinear31 T
  closed _ := rfl
  unit x := T.unitH x
  assoc {A B C D p q r n z} h e x y w :=
    T.reassocH h e rfl (show p+(q+r)=z by omega) x y w
  leibniz {A B C p q n} e x y := by
    change (0 : T.Hom A C (n+1)) =
      actualTableHCompLinear31 T (show p+1+q=n+1 by omega) 0 y +
        twist p (actualTableHCompLinear31 T (show p+(q+1)=n+1 by omega) x 0)
    by_cases h : p % 2 = 0 <;> simp [DiagonalWeights.twist,h]

theorem actualTableHOnly_compRead31 {A B C : S} {p q n : ℤ} (e : p+q=n)
    (x : T.Hom B C p) (y : T.Hom A B q) :
    (actualTableHOnly31 T).m e x y = T.comp e x y := rfl

#print axioms actualTableHOnly31
#print axioms actualTableHOnly_compRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
