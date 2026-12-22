import HigherReconstruction.D5GeoRealSimple
import HigherReconstruction.D5GeoDiskMatrix

/-!
Apply both external results to the actual base change of the completed
algebra. The matrix equivalence is induced by the left action of the
algebra on its unique simple, with its specified second projector.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open Transfer
open scoped TensorProduct
attribute [local instance] disk_finite fibre
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 960000

open Simples HHPrimitive
attribute [local instance] SimpleRep.add SimpleRep.field SimpleRep.action SimpleRep.tower
  SimpleRep.finite SimpleRep.simple

variable [CharZero K] {F : Type u} [Field F] [Algebra (Base K) F]

theorem splitting_from_cb (c : K) (inj : Function.Injective (algebraMap (Base K) F))
    (roots : Block.RootCondition F) (cb : CB F) (euler : CBK F) : Nonempty (Splitting c) := by
  let ψ : K →+* F := (algebraMap (Base K) F).comp PowerSeries.C
  letI : CharZero F := ⟨fun _ _ h => Nat.cast_injective (R:=K)
    (ψ.injective (by rw [map_natCast,map_natCast,h]))⟩
  have p := disk_change_presented c F
  letI := Length.finite p
  obtain ⟨Z,_,_,bij,sz,rank⟩ := rigid_representation p euler roots cb (one_criterion c inj)
  refine ⟨{ F := F
            inj := inj
            M := Z.carrier
            j := AlgEquiv.ofBijective (act F _ Z.carrier) bij
            seven := sz
            two := ?_ }⟩
  exact rank

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
