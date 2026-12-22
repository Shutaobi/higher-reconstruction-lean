import HigherReconstruction.DiagonalPaintSolo
import HigherReconstruction.DiagonalGraphPositive

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000


namespace MonoObject
variable {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
open Table.Walk PointRecovery.Morita.Hoch
universe r

def strictUnit (U : DiagonalDGA.Algebra.{u,max u v} k) : (Table.single U).Strict where
  z _ := ⟨U.u,U.du⟩
  commute a := (U.unit a).1.trans (U.unit a).2.symm

def identityAt := symbolAt N (Cycle.fromCenter (strictUnit U))

theorem identity_const :
    (identityAt N).val = put g (-1) (N.encode 0 U.u) := by
  have e := symbolAt_eq N (Cycle.fromCenter (strictUnit U))
  change N.Taylor (identityAt N) = _ at e
  have c := N.strict_Taylor (identityAt N) (by
    rw [e]
    exact Cycle.central_positive (strictUnit U) ())
  obtain ⟨a,ha⟩ := c
  have h := N.Taylor_encode (identityAt N) [] PUnit.unit
  rw [e] at h
  change N.encode 0 U.u = corestrict ((identityAt N).val (word [])) at h
  rw [ha,put_read,word_nil,map_one,one_smul] at h
  rw [h,ha]

theorem identity_eq (z : D.bar.cycles (-1)) (a : L k A)
    (hz : z.val = put g (-1) a) (ha : N.encode 0 U.u = a) :
    identityAt N = z := Subtype.ext (by rw [identity_const,ha,hz])

#print axioms strictUnit
#print axioms identity_const
#print axioms identity_eq

end MonoObject
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
