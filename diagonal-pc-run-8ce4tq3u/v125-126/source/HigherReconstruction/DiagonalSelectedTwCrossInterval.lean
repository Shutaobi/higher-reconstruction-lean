import HigherReconstruction.DiagonalSelectedTwMidSelected
import HigherReconstruction.JOTransport

/-! # Preserve the actual unary comparison across the selected interval
A single polarized identity supplies both sides. The temporary
reindexing needed to carry A4 is discarded before reading the
actual comparison. No re-choice of the normalizing map is made
in the final endpoint equality; in odd parity retain its lift. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open LinearRoof
universe z
variable {K : Type z} [Field K] {k I J : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (G : Geometry K k) (T : Palette k I) (R : Palette k J)
  {f : MvPowerSeries I k} {g : MvPowerSeries J k} {d : Bool} {M : ℤ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 7700

theorem cross_interval
    (leftLaw : (G.family T).A4) (cos : Graph.COS41.{0,0} k)
    (large : 3*((Fintype.card I:ℤ)+1) < M)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (q : (G.family T).Cross (G.family R) f g d) :
    ∃ L : Unary.Strict (evenWeights k I) (evenWeights k J),
      Joined T .even M (evenPoint T ((G.family T).actual f))
        (evenPoint T ((G.family T).actual (normalized L g))) ∧
      (d = true → ∃ p, Signed T R ((G.family T).actual f) ((G.family R).actual g)
        M p ∧ downstairs p = L) := by
  have rank : Fintype.card I = Fintype.card J := by
    have r : Nonempty ((I → k) ≃ₗ[k] (J → k)) := by
      cases d
      · exact ⟨evenGL (((G.family T).source f hf).even_input
          ((G.family R).source g hg) q).even.toStrict⟩
      · exact ⟨oddGL (((G.family T).source f hf).odd_input
          ((G.family R).source g hg) q).odd.toStrict⟩
    obtain ⟨i⟩ := r
    simpa only [Module.finrank_pi] using i.finrank_eq
  have rightLaw := G.polarized_by_rank T R rank leftLaw
  obtain ⟨L,h,s⟩ := centered_link _ _ leftLaw rightLaw hf hg cos q large
  have path := h.2.2
  rw [G.endpoint] at path
  exact ⟨L,path,s⟩

#print axioms cross_interval
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
end
