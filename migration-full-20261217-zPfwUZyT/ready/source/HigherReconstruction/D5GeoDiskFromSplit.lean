import HigherReconstruction.D5GeoDiskMatrix
import HigherReconstruction.D5GeoDiskGraded

/-!
The marked disk comparison on the actual graded cohomology of Q.
Inputs are individual comparison arrows and geometric duality data;
a realization over the special fibre and a generic splitting suffice. No equality of dg algebras or of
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

attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
variable [CharZero K] {c d : K} {A A' L L' : AlgebraDG K}

theorem graded_of_split (b : Booth A L) (b' : Booth A' L')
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
    (s : Splitting c) (s' : Splitting d)
    (a : Surface (p.folded m)) (a' : Surface (q.folded n)) :
    Nonempty (PeriodFold.Pair b b' p q m n (compare c d).iso) := by
  obtain ⟨_,_,_,row,simple⟩ := generic_comparison s' a'
  obtain ⟨w,⟨u⟩,gen,_⟩ := generator s a (dual f)
  obtain ⟨w',⟨u'⟩,_,_⟩ := generator s' a' (dual g)
  exact graded_of_corners b b' h h' p q m n f g squares central row simple u gen.le u'

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
