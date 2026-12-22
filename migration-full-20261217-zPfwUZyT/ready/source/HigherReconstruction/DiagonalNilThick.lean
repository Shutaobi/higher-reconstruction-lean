import HigherReconstruction.DiagonalNilCone
import HigherReconstruction.DiagonalNilSummand
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


universe v
variable {k : Type v} [Field k] {φ : k →+* A} {K : Probe A p} {r : A}

theorem Thick.power (h : Thick φ K U) (hK : Kills K.obj r) :
    ∃ n : ℕ, Nonempty (Kills U.obj (r^n)) := by
  induction h with
  | start => refine ⟨1,?_⟩; rw [pow_one]; exact ⟨hK⟩
  | shift i _ ih =>
    obtain ⟨n,⟨e⟩⟩ := ih
    exact ⟨n,⟨shifted i e⟩⟩
  | extension e _ _ ih jh =>
    obtain ⟨n,⟨f⟩⟩ := ih
    obtain ⟨m,⟨g⟩⟩ := jh
    refine ⟨n+m,?_⟩
    rw [pow_add]
    exact ⟨kills e f g⟩
  | summand e _ ih =>
    obtain ⟨n,g⟩ := ih
    exact ⟨n,Morita.summand_null φ e g⟩

theorem scalar_nil (x : Subtype (Thick φ K)) (hK : Kills K.obj r) :
    IsNilpotent ((Morita.scalar φ (Thick φ K) r).asRing x) := by
  obtain ⟨n,h⟩ := Thick.power x.property hK
  refine (Morita.Table.Center.nil_iff _ _).mpr ⟨n,?_⟩
  rw [Morita.scalar_power,Morita.kills_iff]
  exact h

#print axioms Thick.power
#print axioms scalar_nil
end Cones
end HigherReconstruction.PointRecovery
end
