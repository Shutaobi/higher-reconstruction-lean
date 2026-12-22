import HigherReconstruction.D5GeoOddGround
import HigherReconstruction.D5GeoOddBilinear
import HigherReconstruction.D5GeoOddMarked
import HigherReconstruction.D5GeoOddExtMarked
import HigherReconstruction.D5GeoOddLift

/-!
§5.2 in the actual slice. IW and local duality are requested on the
literal stable Hom over the hypersurface and Čech module of the fixed
ordinary quotient. The comparison on odd cohomology is internal.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1100000

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]
variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

variable [IsScalarTower K S R]
open Through

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
open MF
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

variable {B : Type u} [Ring B] [Algebra K B]
    {A L : AlgebraDG K} (P : F.Even K B) (g : Graded (Roll.L K F) L)

open ResidueDual Odd
variable {D : Type u} [Ring D] [Algebra K D] [Algebra (O K) D] [IsScalarTower K (O K) D]
    (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)
    [IsLocalRing R] (res : Function.Surjective (algebraMap K (R ⧸ IsLocalRing.maximalIdeal R)))

set_option maxRecDepth 4500
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 110000

def supportChart : Chart K D := by
  letI : Module.Finite (O K) D := Module.Finite.of_basis Q.basis
  exact Ground.chart (Q.q.comp φ.toAlgHom) (Q.onto.comp φ.surjective) res

abbrev IWInput :=
  IW Q (supportChart φ Q res) (U.stableActions ((U.even K).transport φ))

variable (I : U.IWInput φ Q res)

def foldedDuality : Chart.Duality Q (supportChart φ Q res)
    ((g.period (Roll.period K F)).folded (g.mark (Roll.mark ((U.even K).transport φ)))).actions := by
  letI : IsScalarTower K (supportChart φ Q res).T (StableHom R M U.syz) :=
    (inferInstance : IsScalarTower K R (StableHom R M U.syz))
  exact I.duality _ (U.foldedStable ((U.even K).transport φ) g)
    (U.foldedStable_left _ g) (U.foldedStable_right _ g)

theorem folded_rep (x : F.ZU K) :
    (U.foldedDuality g φ Q res I).booth
      ((Roll.models ((U.even K).transport φ) g).odd.q x) =
      descend (U.oddAct U.opposite x) :=
  U.foldedStable_apply _ g x


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
