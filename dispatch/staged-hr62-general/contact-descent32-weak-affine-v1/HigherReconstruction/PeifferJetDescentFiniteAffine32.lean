import HigherReconstruction.PeifferFiniteAffineRational32
import HigherReconstruction.PeifferJetDescent

/-! Frozen §3.2 on the actual finite contact transporter equations.
Only the cited weak polynomial rational point assertion and the existing
Chevalley open-piece assertion enter. The compatible family and resulting
formal substitution are the original ones. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
open Moser.AffineZariski Characteristic.K.HExt.Polar
universe u v w
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
variable (K : Type w) [Field K] [Algebra k K]
set_option maxRecDepth 3000

theorem move_point_finiteAffine32 (weak : FiniteAffineRationalPoints32 k)
    (F G : MvPowerSeries J k) {n : ℕ}
    (p : Transport K (coordIdeal K J) (MvPowerSeries.map (algebraMap k K) F)
      (MvPowerSeries.map (algebraMap k K) G) n) :
    Nonempty (Transport k (coordIdeal k J) F G n) := by
  obtain ⟨g,hg⟩ := Frame.rational_of_finiteAffine32 (basis k J n) (basis K J n)
    (extend (algebraMap k K) J n) (extend_repr _) (extend_basis _) weak
    (cut (k:=k) (coordIdeal k J) n F) (cut (k:=k) (coordIdeal k J) n G)
    ⟨p.val,by rw [extend_cut,extend_cut]; exact p.property⟩
  exact ⟨⟨g,hg⟩⟩

theorem rational_points_finiteAffine32 (weak : FiniteAffineRationalPoints32 k)
    (F G : MvPowerSeries J k)
    (e : MvPowerSeries J K ≃ₐ[K] MvPowerSeries J K) (u : (MvPowerSeries J K)ˣ)
    (h : e (MvPowerSeries.map (algebraMap k K) F) =
      u.val * MvPowerSeries.map (algebraMap k K) G) (n : ℕ) :
    Nonempty (Transport k (coordIdeal k J) F G n) := by
  obtain ⟨p⟩ := transport_at _ _ e u h n
  exact move_point_finiteAffine32 K weak F G p

omit [DecidableEq J] in
theorem descend_finiteAffine32 (ch : ChevalleyOpen k) (weak : FiniteAffineRationalPoints32 k)
    (F G : MvPowerSeries J k)
    (h : Contact (MvPowerSeries.map (algebraMap k K) F)
      (MvPowerSeries.map (algebraMap k K) G)) : Contact F G := by
  classical
  obtain ⟨e,_,⟨u,rfl⟩,eq⟩ := h
  obtain ⟨σ,t,ok⟩ := contact_of_jets ch F G (rational_points_finiteAffine32 K weak F G e u eq)
  exact ⟨σ,t.val,t.isUnit,ok⟩

#print axioms move_point_finiteAffine32
#print axioms rational_points_finiteAffine32
#print axioms descend_finiteAffine32
end HigherReconstruction.ContactDescent.Disk
