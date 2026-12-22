import HigherReconstruction.OddRoofAction
import HigherReconstruction.OddRoofCFSlotU
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeCliffordDu31

open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarMarked
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]


theorem nativeDu_sign31 (P : Palette k I) (x : Exterior k I) :
    Laurent.du P (KoszulWick.sign x) = KoszulWick.sign (Laurent.du P x) := by
  let S : Module.End k (Exterior k I) :=
    (KoszulWick.sign (R := Periodic k)).toLinearMap.restrictScalars k
  have e : (euler P).comp S = S.comp (euler P) := by
    apply P.basic.ext
    intro z
    have g := grade_piece P (P.evenFrame.degree z)
    change S (P.basic z) = _ at g
    obtain ⟨a, ha⟩ : ∃ a : k, S (P.basic z) = a • P.basic z := ⟨_, g⟩
    obtain ⟨b, hb⟩ : ∃ b : k, euler P (P.basic z) = b • P.basic z := by
      rw [euler_basis]
      exact ⟨_, rfl⟩
    change euler P (S (P.basic z)) = S (euler P (P.basic z))
    calc
      _ = a • euler P (P.basic z) := (congrArg (euler P) ha).trans ((euler P).map_smul a _)
      _ = a • (b • P.basic z) := congrArg (fun t : Exterior k I => a • t) hb
      _ = (a*b) • P.basic z := (mul_smul a b _).symm
      _ = (b*a) • P.basic z := congrArg (fun t : k => t • P.basic z) (mul_comm a b)
      _ = b • (a • P.basic z) := mul_smul b a _
      _ = b • S (P.basic z) := congrArg (fun t : Exterior k I => b • t) ha.symm
      _ = S (b • P.basic z) := (S.map_smul b _).symm
      _ = _ := congrArg S hb.symm
  have he : euler P (KoszulWick.sign x) = KoszulWick.sign (euler P x) :=
    LinearMap.congr_fun e x
  calc
    _ = period k (-1) • euler P (KoszulWick.sign x) := Laurent.du_apply P _
    _ = period k (-1) • KoszulWick.sign (euler P x) :=
      congrArg (fun t : Exterior k I => period k (-1) • t) he
    _ = KoszulWick.sign (period k (-1) • euler P x) :=
      ((KoszulWick.sign (R := Periodic k)).toLinearMap.map_smul (period k (-1)) (euler P x)).symm
    _ = _ := rfl

#print axioms nativeDu_sign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeCliffordDu31
end
