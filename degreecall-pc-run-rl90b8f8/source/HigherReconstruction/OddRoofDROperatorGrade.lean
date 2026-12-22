import HigherReconstruction.OddRoofDRIntegerGrade
import HigherReconstruction.OddRoofDRFixedSumSigns

/-! The target unary and binary parts both raise integer degree by one.
The proof does not require their total square or any source equation. For each output length the only
input lengths are the same length and its successor. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
open Finset DiscChart TargetAction InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 155000
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ) {m : ℕ} {p : ℤ}
local notation "G₀" => Degree P W
local notation "J" => fixed (k:=k) G₀

theorem packet_mem (u : Fin m → Packet P W) :
    packetWord P W u ∈ componentSpace G₀ m (∑ i, (u i).1) :=
  pure_mem G₀ (fun i => (u i).1) (fun i => (u i).2)

variable [CharZero k]

theorem unary_grade {x : J m} (h : x.val ∈ componentSpace G₀ m p) :
    (unaryFixed P W m x).val ∈ componentSpace G₀ m (p+1) := by
  rw [unaryFixed_read]
  refine on_letters G₀ G₀ (TargetUnary.targetUnary P W m) (fun q => q+1) ?_ h
  intro d y
  rw [pure_packetWord,unary_packetWord]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have e := packet_mem P W (raiseWord P W (packetOf P W d y) i)
  rw [raiseWord_grade] at e
  exact e

theorem binary_grade {x : J (m+1)} (h : x.val ∈ componentSpace G₀ (m+1) p) :
    (binaryFixed P W m x).val ∈ componentSpace G₀ m (p+1) := by
  rw [binaryFixed_read]
  refine on_letters G₀ G₀ (TargetCoBinary.binary P W m) (fun q => q+1) ?_ h
  intro d y
  rw [pure_packetWord,binary_packetWord]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have e := packet_mem P W (contractWord P W (packetOf P W d y) i)
  rw [contractWord_grade] at e
  exact e

theorem target_grade (x : Carrier P W)
    (hx : ∀ n, (projection P W n x).val ∈ componentSpace G₀ n p) (n : ℕ) :
    (projection P W n (totalDifferential P W x)).val ∈ componentSpace G₀ n (p+1) := by
  rw [← LinearMap.comp_apply,projection_totalDifferential,LinearMap.add_apply,
    LinearMap.comp_apply,LinearMap.comp_apply]
  exact Submodule.add_mem _ (unary_grade P W (hx n)) (binary_grade P W (hx (n+1)))

#print axioms unary_grade
#print axioms binary_grade
#print axioms target_grade
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
