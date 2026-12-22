import HigherReconstruction.HRThree

/-!
# Clear denominators on generators in a local hypersurface chart
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R : Type u} [CommRing S] [CommRing R] {p I : Ideal S}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800



namespace Chart
variable [IsLocalRing R] (c : Chart p I R) [hp : p.IsPrime]

def extended (J : Ideal S) : Ideal R where
  carrier := { y | ∃ s ∉ p, ∃ x ∈ J, c.π s * y = c.π x }
  zero_mem' := ⟨1,hp.one_notMem,0,J.zero_mem,by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro a b ⟨s,hs,x,hx,h⟩ ⟨t,ht,z,hz,g⟩
    refine ⟨s*t,hp.mul_notMem hs ht,t*x+s*z,J.add_mem (J.mul_mem_left _ hx)
      (J.mul_mem_left _ hz),?_⟩
    rw [map_mul,mul_add,map_add,map_mul,map_mul,←h,←g]
    ring
  smul_mem' := by
    rintro a b ⟨s,hs,x,hx,h⟩
    obtain ⟨r,t,ht,g⟩ := c.num a
    refine ⟨s*t,hp.mul_notMem hs ht,r*x,J.mul_mem_left _ hx,?_⟩
    rw [smul_eq_mul,map_mul,map_mul,←g,←h]
    ring

theorem mem_extended {J : Ideal S} (hj : I ≤ J) (y : S) :
    c.π y ∈ c.extended J ↔ At p J y := by
  constructor
  · rintro ⟨s,hs,x,hx,h⟩
    have e : c.π (s*y-x)=0 := by rw [map_sub,map_mul,h,sub_self]
    obtain ⟨t,ht,m⟩ := (c.zero _).mp e
    rw [mul_sub,←mul_assoc] at m
    exact ⟨t*s,hp.mul_notMem ht hs,(J.sub_mem_iff_left (J.mul_mem_left t hx)).mp (hj m)⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,s*y,h,(map_mul _ _ _).symm⟩

#print axioms extended
#print axioms mem_extended
end Chart

end HigherReconstruction.D5Contact.Formal.Geometry.Height

