import HigherReconstruction.DiagonalPointResidue
import HigherReconstruction.DiagonalPointIdeal

/-!
# The actual all-E₂₂ corner has local H⁰ and nilpotent residue kernel
This choice of equivalent hyperbolic projectors fixes the vacuum.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
open MvPowerSeries FormalSeriesPartial CompletedDiagonalSpecialization DiagonalOrdinary
open Characteristic.K.Axis.MatrixBar
variable {k : Type u} [Field k] [Fintype I] {b : I → P k I} {s : Option I} {U : Set I}
open Characteristic.K.Axis.Hyper
universe w
variable {J : Type w} {T : Finset I} {y w : J → I} {x : ordinary k I}
open Characteristic.K Characteristic.K.Axis DiagonalDGA DiagonalClasses DiagonalTower
variable [Fintype J] [CharZero k] (B : Blocks T b y w)
    (ad : Adapted T b) (d : Shape s (Set.range w) b)
local notation "PR" => (B.ordinaryP ad (fun _ => true))
local notation "CP" => (Characteristic.Corner.Idem.algebra PR)
local notation "ZP" => (cycles (DiagonalDGA.Algebra.c CP) 0)
local notation "HP" => (H0 (CP))
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800

theorem via_local {R S : Type*} [Ring R] [Ring S] [IsLocalRing R] (e : R ≃+* S) :
    IsLocalRing S := by
  letI : Nontrivial S := e.injective.nontrivial
  constructor
  intro a b he
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  have t : x+y=1 := e.injective (by rwa [map_add,map_one])
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one t).imp (fun h => h.map e) (fun h => h.map e)

theorem kernel_power : (RingHom.ker (residue B ad d)) ^ (Fintype.card I + 2) = ⊥ := by
  apply words_kill
  intro t h ht
  exact word B ad d t h ht.ge

include d in
theorem ordinary_local : IsLocalRing HP := by
  apply local_from_kernel (residue B ad d) (H0.base (CP)) (split B ad d) (H0.central (CP))
  intro X hX
  refine ⟨Fintype.card I + 2,?_⟩
  have h := Ideal.pow_mem_pow (I:=RingHom.ker (residue B ad d)) (x:=X) hX (Fintype.card I + 2)
  rw [kernel_power] at h
  exact h

include d in
theorem twisted_local (M : Omission T b) (a : k) :
    IsLocalRing (H0 (B.twistedP M a (fun _ => true)).algebra) := by
  haveI : IsLocalRing (H0 (B.ordinaryP M.ad (fun _ => true)).algebra) := ordinary_local B M.ad d
  have q := B.corner_quasi M a (fun _ => true)
  let e := (H0.via (B.toOrdinary M.ad _) q.1).symm.trans (H0.via (B.toTwist M a _) q.2)
  exact via_local e

#print axioms kernel_power
#print axioms ordinary_local
#print axioms twisted_local
end HigherReconstruction.PointRecovery.Corner
end
