import HigherReconstruction.OddRoofDRLiteralSourceAnti

/-! A pair of exact odd square-zero coderivations and the literal signed
Taylor intertwiner. This declaration is about the finite-length direct
sums. It does not by itself assert a completed MC equivalence. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
open DiscChart Homogeneous.Collector Homogeneous.Collector.TargetInvariant.SumLength
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open scoped TensorProduct Classical
set_option Elab.async false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

structure SignedDifferential {X : Type} [AddCommMonoid X] [Module k X]
    (D S : X →ₗ[k] X) (cut : X →ₗ[k] (X ⊗[k] X)) : Prop where
  parity : S.comp S = LinearMap.id
  odd : D.comp S = (-1:k) • (S.comp D)
  square : D.comp D = 0
  leibniz : cut.comp D =
    ((TensorProduct.map D (LinearMap.id : X →ₗ[k] X) + TensorProduct.map S D) :
      (X ⊗[k] X) →ₗ[k] (X ⊗[k] X)).comp cut

local notation "D₁" => sourceDifferential (k:=k) (W:=W) o
local notation "S₁" => sourceParity (k:=k) (I:=I) (W:=W)
local notation "Δ₁" => sourceDeconcat (k:=k) (I:=I) (W:=W)
local notation "D₂" => totalDifferential P W
local notation "S₂" => totalParity P W
local notation "Δ₂" => deconcat P W

structure MatchedOperators (T : Series P W) : Prop where
  sourceLaw : SignedDifferential D₁ S₁ Δ₁
  targetLaw : SignedDifferential D₂ S₂ Δ₂
  chain : (D₂).comp (canonicalTaylor T) = (canonicalTaylor T).comp D₁
  even : (S₂).comp (canonicalTaylor T) = (canonicalTaylor T).comp S₁
  cuts : (Δ₂).comp (canonicalTaylor T) =
    (TensorProduct.map (canonicalTaylor T) (canonicalTaylor T)).comp Δ₁

theorem selected_operators (hw : 1 < W) (s : Seven (augment (Configuration.raw A o P)) o) :
    MatchedOperators o P ((Cubic.selected A o P).flow hw) where
  sourceLaw := ⟨actual_source_parity_square,selected_source_anti A o P hw s,
    selected_source_square A o P hw s,source_coLeibniz o⟩
  targetLaw := ⟨totalParity_square P W,totalDifferential_anti P W,
    totalDifferential_square_zero P W,totalDifferential_coLeibniz P W⟩
  chain := selected_total_chain A o P hw s
  even := canonicalTaylor_parity _
  cuts := canonicalTaylor_coalgebra _

#print axioms selected_operators
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
