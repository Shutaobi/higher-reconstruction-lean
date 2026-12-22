import HigherReconstruction.DiagonalAngularStarFibre
import HigherReconstruction.DiagonalAngularStarCanonical
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace Occurrence
variable {P : Palette k I} {j : Weight.Key I} {G : Decorated P 0 n}

theorem raw_count (h : Binding (fun _ => j) G) :
    (raw P o j.s j.e n).count (canonical P o j G) = multiplicity j := by
  have a := raw_spec P o j n
  generalize raw P o j.s j.e n = l at a ⊢
  cases a with
  | off m b ne =>
    have eq := (length h).symm.trans (Weight.CellLink.key_arity m b)
    exact (ne (by exact_mod_cast eq)).elim
  | on m b =>
    exact (stars_count P m (Tau.flags P G) _ (occurrence_count h)).trans (factorials h)

omit [DecidableEq I] in
theorem positive (j : Weight.Key I) : 0 < multiplicity j :=
  Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

theorem canonical_present (h : Binding (fun _ => j) G) :
    canonical P o j G ∈ raw P o j.s j.e n :=
  List.count_pos_iff.mp ((raw_count o h).symm ▸ positive j)

omit [CharZero k] in
theorem raw_fixed (h : G ∈ raw P o j.s j.e n) :
    G = canonical P o j G := by
  have a := raw_spec P o j n
  generalize raw P o j.s j.e n = l at a h
  cases a with
  | off m b ne => exact (List.not_mem_nil h).elim
  | on m b =>
    obtain ⟨σ,_,rfl⟩ := List.mem_map.mp h
    rw [canonical,Tau.read_flags]

theorem full_iff (h : Binding (fun _ => j) G) (hg : G.toGraph = graph n) :
    G ∈ raw P o j.s j.e n ↔ Conventions P o j G := by
  rw [← criterion o hg h]
  exact ⟨fun e => raw_fixed o e,fun e => e.symm ▸ canonical_present o h⟩

theorem full_count (h : Binding (fun _ => j) G) (hg : G.toGraph = graph n) :
    (raw P o j.s j.e n).count G = if Conventions P o j G then multiplicity j else 0 := by
  split
  · rename_i e
    rw [(criterion o hg h).mpr e,raw_count o h]
  · rename_i ne
    exact List.count_eq_zero_of_not_mem (fun e => ne ((full_iff o h hg).mp e))

theorem orientation (h : Binding (fun _ => j) G) :
    ∃! π : Equiv.Perm (Slot 0 n),
      shifted π = G.toGraph ∧
      let H := permute G π.symm
      H.toGraph = graph n ∧ H.incomingOrder = inputs n ∧
      (raw P o j.s j.e n).count (canonical P o j H) = multiplicity j ∧
      (raw P o j.s j.e n).count H = if Conventions P o j H then multiplicity j else 0 := by
  obtain ⟨π,hπ,hu⟩ := unique_shift G.toGraph
  have g := align π hπ
  have r := permute_binding G π.symm h
  exact ⟨π,⟨hπ,g,forced_inputs g,raw_count o r,full_count o r g⟩,fun p hp => hu p hp.1⟩

#print axioms raw_count
#print axioms canonical_present
#print axioms full_iff
#print axioms full_count
#print axioms orientation
end Occurrence

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

