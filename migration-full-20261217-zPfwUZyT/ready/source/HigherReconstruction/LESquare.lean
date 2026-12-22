import HigherReconstruction.LEParity

/-! In all amplitudes, the convolution term satisfies q b = d q.
The projected identity detects the whole square. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

namespace Coordinates
variable (P : Coordinates X)

open BarMarked BarNormalizedDefect BarDesuspension HHArityCone BarStageRestriction
open Characteristic.Unfold COS.Back
open scoped TensorProduct

theorem q_parity :
    (quadratic P.w P.take).comp (parity P.w) =
      combine X.val P.take (P.take.comp (parity P.w)) := by
  rw [quadratic,conv_pre _ _ _ (parity_coal _),P.involution]

theorem q_commutes :
    (quadratic P.w P.take).comp P.differential = X.val.d.comp (quadratic P.w P.take) := by
  have db := dg_odd X.val P.w (P.take.comp (parity P.w)) P.take
    (weight_parity X.val P.w _ P.take_weight)
  have qb := P.raw_conv (P.take.comp (parity P.w)) P.take
  rw [P.involution] at db
  rw [P.involution,P.anti,P.twisting,LinearMap.add_comp,LinearMap.neg_comp,P.q_parity] at qb
  change (combine X.val (P.take.comp (parity P.w)) P.take).comp P.differential =
    X.val.d.comp (combine X.val (P.take.comp (parity P.w)) P.take)
  rw [qb,db]
  have assoc := P.convolution_assoc P.take (P.take.comp (parity P.w)) P.take
  unfold combine at *
  simp only [quadratic,LinearMap.comp_assoc,conv_neg₁,conv_add₁,conv_neg₂,conv_add₂,assoc]
  abel

theorem projected :
    (P.take.comp P.differential).comp P.differential = 0 := by
  have d2 : X.val.d.comp (X.val.d.comp P.take) = 0 :=
    LinearMap.ext (fun x => X.val.valid.square (P.take x))
  rw [P.twisting,LinearMap.add_comp,LinearMap.neg_comp,LinearMap.comp_assoc,
    P.twisting,LinearMap.comp_add,LinearMap.comp_neg,d2,P.q_commutes]
  abel

theorem raw_square :
    P.differential.comp P.differential = 0 := by
  apply (Smith.square_relative P.sign_grade).detect rfl rfl
  apply LinearMap.ext
  intro z
  apply P.r.injective
  rw [LinearMap.zero_apply,map_zero]
  exact LinearMap.congr_fun P.projected z

#print axioms q_parity
#print axioms q_commutes
#print axioms projected
#print axioms raw_square
end Coordinates
end HigherReconstruction.HHPrimitive.Anchor.Local
end
