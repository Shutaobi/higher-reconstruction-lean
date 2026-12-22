import HigherReconstruction.D5GeoDiskProducts
import HigherReconstruction.D5GeoGradedPair

/-!
The marked disk comparison on the actual graded cohomology of Q.
Inputs are individual comparison arrows and geometric duality data;
the corner criterion is exposed. No equality of dg algebras or of
Postnikov classes is asserted here.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 720000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

attribute [local instance] fibre
variable [CharZero K] {c d : K} [Module.Finite (Base K) (Quot c)]
    [Module.Finite (Base K) (Quot d)] {A A' L L' : AlgebraDG K}

theorem graded_of_corners (b : Booth A L) (b' : Booth A' L')
    (h : A.Connective) (h' : A'.Connective)
    (p : PeriodFold.Period L) (q : PeriodFold.Period L')
    (m : Mark L (Quot c)) (n : Mark L' (Quot d))
    {C : ResidueDual.Chart K (Red K (Quot c))} {D : ResidueDual.Chart K (Red K (Quot d))}
    (f : ResidueDual.Chart.Duality (build (separated c)) C (p.folded m).actions)
    (g : ResidueDual.Chart.Duality (build (separated d)) D (q.folded n).actions)
    (squares : ∀ x : K, ∃ y, y^2=x)
    (central : ∀ (r : Base K) (v : q.Target),
       q.ordinary n (algebraMap (Base K) (Quot d) r)*v =
       v*q.ordinary n (algebraMap (Base K) (Quot d) r))
    (row : Odd.Row K (second d)) (simple : GenericallyScalar K (second d))
    {w : p.Target} (u : OddUnit (p.folded m) (second c) w)
    (gen : (p.folded m).B ≤ (p.folded m).sandwiches w)
    {w' : q.Target} (u' : OddUnit (q.folded n) (second d) w') :
    Nonempty (PeriodFold.Pair b b' p q m n (compare c d).iso) := by
  obtain ⟨F,e,o,_⟩ := folded_from_dualities f g squares central row simple u gen u'
  exact ⟨PeriodFold.Pair.ofMarked b b' h h' F e o⟩

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
