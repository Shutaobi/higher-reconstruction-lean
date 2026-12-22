import HigherReconstruction.PeifferActualNodeBoothCutThetaSplit31
import HigherReconstruction.PeifferActualNodeBoothCutEpsilon31
import HigherReconstruction.DiagonalBoothTableSplitSandwich31

/-! The literal degree −1 image of the original quotient generator
at the full-SY label (Λe)[0]. We sandwich exactly the already chosen
primitive at (eΛe)[0], not any primitive of a cohomology-level e. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open SYStalk.OmegaCup31 PointRecovery.Morita
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

def actualNodeBoothRegularH31 :
    ((actualNodeBoothSYTable31 k).hom (actualNodeBoothRegularColumnStalk31 k) (actualNodeBoothRegularColumnStalk31 k)).X (-1) :=
  Table.boothSplitSandwich31 (actualNodeBoothSYTable31 k) (actualNodeBoothCutThetaProj31 k) (actualNodeBoothCutThetaIncl31 k)
    (actualNodeBoothRightECutEpsilon31 k)

theorem actualNodeBoothRegularH_d31 :
    ((actualNodeBoothSYTable31 k).hom (actualNodeBoothRegularColumnStalk31 k) (actualNodeBoothRegularColumnStalk31 k)).d (-1)
      (actualNodeBoothRegularH31 k) = (actualNodeBoothCutThetaE31 k).val :=
  (Table.boothSplitSandwich_d31 (actualNodeBoothSYTable31 k) (actualNodeBoothCutThetaProj31 k) (actualNodeBoothCutThetaIncl31 k)
    (actualNodeBoothRightECutEpsilon31 k) (actualNodeBoothRightECutEpsilon_d31 k)).trans
      (actualNodeBoothCutTheta_ip31 k)

theorem actualNodeBoothRegularH_eh31 :
    (actualNodeBoothSYTable31 k).m (zero_add (-1)) (actualNodeBoothCutThetaE31 k).val (actualNodeBoothRegularH31 k) =
      actualNodeBoothRegularH31 k := by
  rw [← actualNodeBoothCutTheta_ip31 k]
  exact Table.boothSplitSandwich_left31 (actualNodeBoothSYTable31 k) (actualNodeBoothCutThetaProj31 k) (actualNodeBoothCutThetaIncl31 k)
    (actualNodeBoothRightECutEpsilon31 k) (actualNodeBoothCutTheta_pi31 k)

theorem actualNodeBoothRegularH_he31 :
    (actualNodeBoothSYTable31 k).m (add_zero (-1)) (actualNodeBoothRegularH31 k) (actualNodeBoothCutThetaE31 k).val =
      actualNodeBoothRegularH31 k := by
  rw [← actualNodeBoothCutTheta_ip31 k]
  exact Table.boothSplitSandwich_right31 (actualNodeBoothSYTable31 k) (actualNodeBoothCutThetaProj31 k) (actualNodeBoothCutThetaIncl31 k)
    (actualNodeBoothRightECutEpsilon31 k) (actualNodeBoothCutTheta_pi31 k)

#print axioms actualNodeBoothRegularH_d31
#print axioms actualNodeBoothRegularH_eh31
#print axioms actualNodeBoothRegularH_he31
end HigherReconstruction.ResidueDual.Node
