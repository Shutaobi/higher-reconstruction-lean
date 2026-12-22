import HigherReconstruction.PeifferJetField
import HigherReconstruction.PeifferJetFormal
import HigherReconstruction.PeifferJetRational

/-! # Specialization of finite transporter equations from K to k -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
namespace Disk
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
  {n : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

open Moser.InverseLimit
variable {K : Type w} [Field K] [Algebra k K]

theorem move_point (nul : AffineNullstellensatz k) (F G : MvPowerSeries J k)
    (p : Transport K (coordIdeal K J) (MvPowerSeries.map (algebraMap k K) F)
      (MvPowerSeries.map (algebraMap k K) G) n) :
    Nonempty (Transport k (coordIdeal k J) F G n) := by
  obtain ⟨g,hg⟩ := Frame.rational (basis k J n) (basis K J n)
    (extend (algebraMap k K) J n) (extend_repr _) (extend_basis _) nul
    (cut (k:=k) (coordIdeal k J) n F) (cut (k:=k) (coordIdeal k J) n G)
    ⟨p.val,by rw [extend_cut,extend_cut]; exact p.property⟩
  exact ⟨⟨g,hg⟩⟩

theorem rational_points (nul : AffineNullstellensatz k) (F G : MvPowerSeries J k)
    (e : MvPowerSeries J K ≃ₐ[K] MvPowerSeries J K) (u : (MvPowerSeries J K)ˣ)
    (h : e (MvPowerSeries.map (algebraMap k K) F) =
      u.val * MvPowerSeries.map (algebraMap k K) G) (n : ℕ) :
    Nonempty (Transport k (coordIdeal k J) F G n) := by
  obtain ⟨p⟩ := transport_at _ _ e u h n
  exact move_point nul F G p

#print axioms rational_points
end Disk
end HigherReconstruction.ContactDescent

