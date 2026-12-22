import HigherReconstruction.PeifferJetAscent
import HigherReconstruction.PeifferJetCommon

/-! # Transfer across the two specified coefficient embeddings
This is the scalar step of lines 1456–1465, independently of any
construction of the field k₀ or dg data over it. We use a common
overfield rather than choose an isomorphism of algebraic closures. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
open scoped TensorProduct
universe a u v w z
variable (k₀ : Type a) (k : Type u) (K : Type v)
    [Field k₀] [Field k] [Field K] [Algebra k₀ k] [Algebra k₀ K]
set_option maxHeartbeats 1250000
set_option maxRecDepth 3800

open Characteristic.K.HExt.Polar MvPowerSeries Moser.AffineZariski
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

omit [Fintype I] in
theorem Amalgam.series (d : Amalgam k₀ k K) (F : MvPowerSeries I k₀) :
    MvPowerSeries.map d.left (MvPowerSeries.map (algebraMap k₀ k) F) =
    MvPowerSeries.map d.right (MvPowerSeries.map (algebraMap k₀ K) F) := by
  apply MvPowerSeries.ext
  intro i
  simp only [coeff_map]
  exact DFunLike.congr_fun d.same _

theorem Amalgam.transfer (d : Amalgam k₀ k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (card : Fintype.card I = Fintype.card J)
    (F : MvPowerSeries I k₀) (G : MvPowerSeries J k₀)
    (h : Contact (MvPowerSeries.map (algebraMap k₀ K) F)
      (MvPowerSeries.map (algebraMap k₀ K) G)) :
    Contact (MvPowerSeries.map (algebraMap k₀ k) F)
      (MvPowerSeries.map (algebraMap k₀ k) G) := by
  letI : Algebra k d.L := d.left.toAlgebra
  letI : Algebra K d.L := d.right.toAlgebra
  apply Disk.descend_labels d.L ch nul card
  change Contact (MvPowerSeries.map d.left _) (MvPowerSeries.map d.left _)
  rw [d.series k₀ k K,d.series k₀ k K]
  exact Disk.ascend d.L h

theorem transfer (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (card : Fintype.card I = Fintype.card J)
    (F : MvPowerSeries I k₀) (G : MvPowerSeries J k₀)
    (h : Contact (MvPowerSeries.map (algebraMap k₀ K) F)
      (MvPowerSeries.map (algebraMap k₀ K) G)) :
    Contact (MvPowerSeries.map (algebraMap k₀ k) F)
      (MvPowerSeries.map (algebraMap k₀ k) G) := by
  obtain ⟨d⟩ := amalgamation k₀ k K
  exact d.transfer k₀ k K ch nul card F G h

#print axioms Amalgam.series
#print axioms transfer
end HigherReconstruction.ContactDescent

