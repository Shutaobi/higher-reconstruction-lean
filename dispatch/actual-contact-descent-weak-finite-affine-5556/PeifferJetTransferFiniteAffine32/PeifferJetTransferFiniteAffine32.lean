import HigherReconstruction.PeifferJetDescentFiniteAffine32
import HigherReconstruction.PeifferJetTransfer

/-! The two specified embeddings of the *same* countable coefficient
field in frozen §3.2, using the original common-overfield construction.
The ground-field rationalization uses only weak Nullstellensatz. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
open MvPowerSeries Moser.AffineZariski Characteristic.K.HExt.Polar
universe a u v w z
variable {k : Type u} [Field k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
set_option maxRecDepth 3800

namespace Disk
variable (K : Type v) [Field K] [Algebra k K]

theorem descend_labels_finiteAffine32 (ch : ChevalleyOpen k) (weak : FiniteAffineRationalPoints32 k)
    (card : Fintype.card I = Fintype.card J) (F : MvPowerSeries I k) (G : MvPowerSeries J k)
    (h : Contact (MvPowerSeries.map (algebraMap k K) F)
      (MvPowerSeries.map (algebraMap k K) G)) : Contact F G := by
  classical
  let a := Fintype.equivOfCardEq card
  refine (rename_contact a F).trans (descend_finiteAffine32 K ch weak (rename k a F) G ?_)
  rw [← rename_map]
  exact (rename_contact _ _).symm.trans h
end Disk

variable (k₀ : Type a) (k : Type u) (K : Type v)
    [Field k₀] [Field k] [Field K] [Algebra k₀ k] [Algebra k₀ K]

theorem transfer_finiteAffine32 (ch : ChevalleyOpen k) (weak : FiniteAffineRationalPoints32 k)
    (card : Fintype.card I = Fintype.card J)
    (F : MvPowerSeries I k₀) (G : MvPowerSeries J k₀)
    (h : Contact (MvPowerSeries.map (algebraMap k₀ K) F)
      (MvPowerSeries.map (algebraMap k₀ K) G)) :
    Contact (MvPowerSeries.map (algebraMap k₀ k) F)
      (MvPowerSeries.map (algebraMap k₀ k) G) := by
  obtain ⟨d⟩ := amalgamation k₀ k K
  letI : Algebra k d.L := d.left.toAlgebra
  letI : Algebra K d.L := d.right.toAlgebra
  apply Disk.descend_labels_finiteAffine32 d.L ch weak card
  change Contact (MvPowerSeries.map d.left _) (MvPowerSeries.map d.left _)
  rw [d.series k₀ k K,d.series k₀ k K]
  exact Disk.ascend d.L h

#print axioms Disk.descend_labels_finiteAffine32
#print axioms transfer_finiteAffine32
end HigherReconstruction.ContactDescent
