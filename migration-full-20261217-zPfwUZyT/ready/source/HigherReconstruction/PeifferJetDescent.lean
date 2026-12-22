import HigherReconstruction.PeifferJetAssemble
import HigherReconstruction.HHBarCharHExtPolarContact

/-! # §3.2 descent of contact equivalence for commutative formal disks
The two external field hypotheses are exactly the affine
Nullstellensatz and the open-piece form of Chevalley's theorem,
both over the ground field and for all finite sets of coordinates.
No assumption about a transporter, image or family of jets remains.
The extension field need not be algebraically closed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
namespace Disk
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
  {n : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

open Moser.AffineZariski Moser.InverseLimit Characteristic.K.HExt.Polar
variable (K : Type w) [Field K] [Algebra k K]

omit [DecidableEq J] in
theorem descend (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (F G : MvPowerSeries J k)
    (h : Contact (MvPowerSeries.map (algebraMap k K) F)
      (MvPowerSeries.map (algebraMap k K) G)) :
    Contact F G := by
  classical
  obtain ⟨e,_,⟨u,rfl⟩,eq⟩ := h
  obtain ⟨σ,t,ok⟩ := contact_of_jets ch F G (rational_points nul F G e u eq)
  exact ⟨σ,t.val,t.isUnit,ok⟩

#print axioms descend
end Disk
end HigherReconstruction.ContactDescent

