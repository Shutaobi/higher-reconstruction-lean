import HigherReconstruction.JBDepth
import HigherReconstruction.IISection
import HigherReconstruction.PeifferNodeChain

/-!
# Threefold lower bound from the modifying-module depth, without NCCR
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

open FiniteQuotient.Recognition.Periodic.Depth
variable [IsLocalRing R]

theorem lower (h : AtLeast R R 3) : PrimeGrowth.ThreeBelow R := by
  obtain ⟨l,hl,hm,r,_⟩ := h
  rcases l with _|⟨z,_|⟨y,_|⟨x,_|⟨_,_⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at hl <;> try omega
  have hp := (maximalIdeal.isMaximal R).isPrime
  obtain ⟨P,p,a,e⟩ := below _ hp r (Trace.ideal_le hm)
  rw [Weak] at r
  obtain ⟨Q,q,b,f⟩ := below _ p r.1 e
  have r' := r.1
  rw [Weak] at r'
  obtain ⟨T,t,c,_⟩ := below _ q r'.1 f
  exact ⟨T,Q,P,_,t,q,p,hp,c,b,a⟩

theorem on_end {M : Type u} [AddCommGroup M] [Module R M]
    (d : AtLeast R (Module.End R (R × M)) 3) : PrimeGrowth.ThreeBelow R := by
  obtain ⟨l,n,hm,r,_⟩ := d
  have v := Trace.retract (insert R M) _ (split_end R M) l r
  have t := Trace.retract (LinearMap.inl R R M) (LinearMap.fst R R M) rfl l v
  exact lower ⟨l,n,hm,Trace.regular_of_weak hm t⟩

#print axioms lower
#print axioms on_end
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

