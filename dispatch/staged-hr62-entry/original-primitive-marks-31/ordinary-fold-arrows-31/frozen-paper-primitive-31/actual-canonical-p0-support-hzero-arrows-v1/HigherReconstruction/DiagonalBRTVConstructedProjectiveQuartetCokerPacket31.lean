import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31

/-! Access the very same checked τ and its normalization from the
typed packet already used by the actual chart comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {s : Fibre k R F} (p : ConstructedProjectiveQuartetInputs31 s)

def cokerRoute31 (a : Affine F) : actualSYCokerDGRoute31 k F R :=
  actualConstructedProjectiveCokerSmallRoute31
    s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto

def cokerEta31 (a : Affine F) : actualSYCokerDGRouteNormalization31 k s a (p.cokerRoute31 a) :=
  actualConstructedProjectiveCokerNormalization31
    s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto

theorem orlov_forward_cokerRoute31 (a b : Affine F) :
    (p.orlov31 a).forward b = (p.cokerRoute31 a).symm :=
  rfl

#print axioms cokerRoute31
#print axioms cokerEta31
#print axioms orlov_forward_cokerRoute31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
end
