import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfBivariantDiagram21

/-! Conjugate the two actual fixed-row qPerf isomorphisms by the
specified bounded natural isomorphism of the canonical reference
functor. The source is the same stalk cone, and the second isomorphism
ends at the same signed bounded shift. No alternative W/S' or Γ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

local notation "Lq" => (qAc R ⋙ qPerf31 R)
local notation "Fr" => actualSYReferenceSecondFunctor31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
local notation "B₀" => object (s.entryCok T.down)
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
local notation "W₀" => object W
local notation "S₀" => object S'
local notation "A₁" => nativeShift31 (object (s.entryCok Q.down)) 1

def literalFixedStableRowsActualThetaIsoPair21 [Module.Projective R J'.M] :
    ((Th).obj C₀ ≅ (Th).obj W₀) × ((Th).obj S₀ ≅ (Th).obj A₁) :=
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  let d := literalFixedStableRowsQPerfDiagram21 s J' W S' top bot g b' hl hr
  ⟨((η.app C₀).symm ≪≫ (Fr).mapIso d.1.1) ≪≫ η.app W₀,
    ((η.app S₀).symm ≪≫ (Fr).mapIso d.1.2) ≪≫ η.app A₁⟩

#print axioms literalFixedStableRowsActualThetaIsoPair21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
