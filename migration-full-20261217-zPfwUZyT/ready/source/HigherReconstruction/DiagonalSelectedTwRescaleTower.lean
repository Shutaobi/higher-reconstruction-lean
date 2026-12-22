import HigherReconstruction.DiagonalSelectedTwRescaleRoute
import HigherReconstruction.DiagonalKnorrerEligible
import HigherReconstruction.KSHull
/-!
# (iii) to (iv) over the two actual singularity enhancements
No third enhancement on any intermediate hypersurface.  Use the
fixed isomorphism of the two stabilized quotients, the actual entry
functor on the literal factors, and the two given Orlov comparisons.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open PointRecovery PointRecovery.Morita BRTV BRTV.Hyperbolic
open HigherReconstruction.Periodic (Cat)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7900
variable {k I R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {F : P k I}
  {Z : Singularity k R} {W : Singularity k S}


variable [CharZero k] {I' : Type} [Fintype I'] [DecidableEq I']
variable {G : P k I'} {s : Fibre k R F} {t : Fibre k S G}

theorem fixed_full (hf : F ≠ 0) (hg : G ≠ 0)
    (sf : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sg : G ∈ IsLocalRing.maximalIdeal (P k I')^2)
    (root : HHPrimitive.Block.RootCondition k) (kn : Periodicity k)
    (a : Orlov s Z (ordinary F))
    (c : Orlov t W (ordinary G))
    (w : ∃ m n : ℕ, Nonempty (rings F m ≃ₐ[k] rings G n)) : Nonempty (OnPerfect W.model Z.model) := by
  obtain ⟨m,n,⟨e⟩⟩ := w
  obtain ⟨b⟩ := Ambient.make
    (Fibre.ofEquiv (F:=iterate F m) (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m))
    (Fibre.ofEquiv (F:=iterate G n) e) root
    (iterate_sq sf m) (iterate_sq sg n) (iterate_nz hg n)
  let z := ((Hyperbolic.tower kn hf sf m).trans b.route).trans
    (Hyperbolic.tower kn hg sg n).symm
  let r := ((a.forward (affine hf)).trans z).trans (c.forward (affine hg)).symm
  exact ⟨intrinsicPerf _ (singular_ready hg sg c),
    intrinsicPerf _ (singular_ready hf sf a),r.symm⟩

#print axioms fixed_full
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
end
