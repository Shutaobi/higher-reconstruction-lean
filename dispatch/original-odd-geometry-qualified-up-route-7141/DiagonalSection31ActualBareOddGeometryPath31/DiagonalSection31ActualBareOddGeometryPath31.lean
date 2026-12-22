import HigherReconstruction.DiagonalSection31ActualOddGeometryEndpoint31
import HigherReconstruction.DiagonalSection31ActualAdjustedOddComponent31

/-! Use the same selected original cross arrow, with its supplied
COS strictification. The odd unary stays literally the original one
and the resulting path stays on the completed odd complex. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Graph.Angular HigherReconstruction.DiagonalMixed
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
universe u v z
variable {k : Type u} {I J : Type v} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
variable {K : Type z} [Field K]

theorem actualBareOddGeometryPath31 (G : Geometry K k) (P : Palette k I) (R : Palette k J)
    {f : MvPowerSeries I k} {g : MvPowerSeries J k} {M : ℤ}
    (e : (G.family P).A4) (e' : (G.family R).A4)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (cos : Graph.COS41.{u,max u v} k)
    (q : (G.family P).Cross (G.family R) f g true)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    let L := (((G.family P).source f hf).odd_input ((G.family R).source g hg) q).odd.toStrict
    Joined P .odd M (oddPoint P ((G.family P).actual f))
      (oddPoint P ((G.family P).actual (normalized (downstairs L) g))) := by
  obtain ⟨p,hp⟩ := (G.family P).strict_middle (G.family R) e e' cos q
  let a := ((G.family P).source f hf).odd_input ((G.family R).source g hg) p.arrow
  have eq := Graph.same_odd a (((G.family P).source f hf).odd_input ((G.family R).source g hg) q) hp
  have j := actualAdjustedOddJoined31 P R ((G.family P).actual f) ((G.family R).actual g)
    a p.strict large ((G.family P).square e f)
  rw [G.actualOddGeometryEndpoint31 P R] at j
  dsimp only
  rw [← eq]
  exact j

#print axioms actualBareOddGeometryPath31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
