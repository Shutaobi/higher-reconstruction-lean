import HigherReconstruction.DiagonalBRTVNativeKoszulFoldMap31

/-! Exact contraction under an actual homotopy retract of Fold.
The primitive is g·u·f minus the specified homotopy witnessing
g·f~id. No arbitrary idempotent split or new target is assumed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}
variable (i : A ⟶ B) (p : B ⟶ A)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def foldRetractPrimitive31
    (uB : Module.End (P k I) (foldTotalCarrier31 B))
    (η : Module.End (P k I) (foldTotalCarrier31 A)) :
    Module.End (P k I) (foldTotalCarrier31 A) :=
  (foldTotalMap31 p).comp (uB.comp (foldTotalMap31 i)) - η

theorem foldRetractPrimitive_eq31
    (uB : Module.End (P k I) (foldTotalCarrier31 B))
    (η : Module.End (P k I) (foldTotalCarrier31 A))
    (hB : ∀ z, foldTotalCurved31 B (uB z) + uB (foldTotalCurved31 B z) = z)
    (hη : ∀ z, foldTotalMap31 p (foldTotalMap31 i z) - z =
      foldTotalCurved31 A (η z) + η (foldTotalCurved31 A z))
    (z : foldTotalCarrier31 A) :
    foldTotalCurved31 A (foldRetractPrimitive31 i p uB η z) +
      foldRetractPrimitive31 i p uB η (foldTotalCurved31 A z) = z := by
  let DA := foldTotalCurved31 A
  let DB := foldTotalCurved31 B
  let I := foldTotalMap31 i
  let P := foldTotalMap31 p
  have hi (x : foldTotalCarrier31 A) : I (DA x) = DB (I x) :=
    LinearMap.congr_fun (foldTotalMap_curved31 i) x
  have hp (x : foldTotalCarrier31 B) : DA (P x) = P (DB x) :=
    (LinearMap.congr_fun (foldTotalMap_curved31 p) x).symm
  change DA (P (uB (I z)) - η z) + (P (uB (I (DA z))) - η (DA z)) = z
  rw [map_sub DA,hp,hi]
  calc
    _ = (P (DB (uB (I z))) + P (uB (DB (I z)))) -
        (DA (η z) + η (DA z)) := by abel
    _ = P (I z) - (DA (η z) + η (DA z)) := by rw [← map_add P,hB (I z)]
    _ = _ := by rw [← hη z]; abel

#print axioms foldRetractPrimitive_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
