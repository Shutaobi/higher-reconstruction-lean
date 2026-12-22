import HigherReconstruction.FNUpper
import HigherReconstruction.PeifferNodeChain

/-!
# Threefold upper bound from four ambient parameters and the actual hypersurface
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [Algebra S R]

theorem upper (s : Parameters S 4) (h : Hyp S R) : PrimeGrowth.ThreeAbove R := by
  have up {J L : Ideal R} (p : J < L) :
      J.comap (algebraMap S R) < L.comap (algebraMap S R) := by
    rw [lt_iff_le_not_ge,Ideal.comap_le_comap_iff_of_surjective _ h.onto,
      Ideal.comap_le_comap_iff_of_surjective _ h.onto]
    exact ⟨p.le,p.not_ge⟩
  have nz : h.w ≠ 0 := by
    intro hw
    exact zero_ne_one (h.reg (show h.w*0=h.w*1 from by rw [hw,zero_mul,zero_mul]))
  intro A B C D E a b c d e ab bc cd de
  let q := algebraMap S R
  letI : (D.comap q).IsPrime := d.comap q
  have le : Ideal.span {h.w} ≤ A.comap q := by
    rw [Ideal.span_singleton_le_iff_mem]
    change algebraMap S R h.w ∈ A
    rw [h.kill]; exact A.zero_mem
  have sm : D.comap q < maximalIdeal S :=
    (up de).trans_le (le_maximalIdeal (e.comap q).ne_top)
  exact Prime.upper s _ sm nz
    ⟨_,c.comap q,up cd,_,b.comap q,up bc,_,a.comap q,le,up ab⟩

#print axioms upper
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

