import HigherReconstruction.PeifferJetChevalley
import HigherReconstruction.PeifferJetLimit
import HigherReconstruction.PeifferJetLift
import HigherReconstruction.JetImages

/-! # Actual compatible commutative contact transformations
The closed-image argument is applied to the concrete family, not to
an abstract transporter inverse system supplied as a hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
namespace Disk
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
  {n : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

open Moser.AffineZariski Moser.InverseLimit TopologicalSpace
attribute [local instance] prime

theorem simultaneous (ch : ChevalleyOpen k) (F G : MvPowerSeries J k)
    (points : ∀ n, Nonempty (Transport k (coordIdeal k J) F G n)) :
    ∃ p : ∀ n, Transport k (coordIdeal k J) F G n, ∀ n,
      lower (coordIdeal k J) F G (n+1) n (Nat.le_succ n) (p (n+1)) = p n := by
  let I := coordIdeal k J
  letI : ∀ n, TopologicalSpace (group k (Layer k J n)) :=
    fun n => Frame.topology (basis k J n)
  letI : ∀ n, NoetherianSpace (group k (Layer k J n)) :=
    fun n => Frame.noetherian (basis k J n)
  refine JetImages.compatible_jets_of_coset_pieces
    (G:=fun n => group k (Layer k J n)) (T:=fun n => Transport k I F G n)
    (lower I F G) (lower_comp I F G) points
    (fun _ => Subtype.val) (fun _ => continuous_subtype_val)
    (fun n => Frame.left (basis k J n)) (fun n => Frame.right (basis k J n))
    (fun n => Frame.inverse (basis k J n)) ?_
  intro m n h
  obtain ⟨p⟩ := points m
  obtain ⟨U,ho,hn,hs⟩ := Frame.projected_piece (basis k J m) (basis k J n) ch
    (cut (k:=k) I m F) (drop (k:=k) I h) (drop_surjective I h)
    (restrict I h) (restrict_apply I h)
  exact ⟨_,_,U,ho,hn,hs,lower_range I F G h p⟩

theorem contact_of_jets (ch : ChevalleyOpen k) (F G : MvPowerSeries J k)
    (points : ∀ n, Nonempty (Transport k (coordIdeal k J) F G n)) :
    ∃ (e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries J k) (u : (MvPowerSeries J k)ˣ),
      e F = u.val * G := by
  letI : IsAdicComplete (coordIdeal k J) (MvPowerSeries J k) := coordinate_adic_complete
  obtain ⟨p,h⟩ := simultaneous ch F G points
  exact from_levels _ F G p h

#print axioms simultaneous
#print axioms contact_of_jets
end Disk
end HigherReconstruction.ContactDescent

