import HigherReconstruction.JBFlags
import HigherReconstruction.JBUpper
import HigherReconstruction.JASmall
import HigherReconstruction.IRDead

/-!
# Optional §5 constructors with no separate dimension flag or singular-support input
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



namespace LowPrime
variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
  [Algebra S R]
  (s : Depth.Parameters S 4) (h : Hyp S R) (n : Height.Normal R)
  (r : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (z : ¬ regularSystem (maximalIdeal R))
  (d : Depth.AtLeast R (Module.End R (R × M)) 3)

include s h d in
omit [IsNoetherianRing R] [IsDomain R] in
theorem dimension : PrimeGrowth.Three R :=
  ⟨on_end d,upper s h⟩

include s h n in
omit [IsLocalRing R] in
theorem bound : DimensionAtMostOne (singularPrimes R) :=
  small n (upper s h)

def modifying (noFree : IsEmpty (Corner R M)) : Generator k R M where
  S := S
  sys := s
  eqn := h
  normal := n
  dim := dimension s h d
  res := r
  singular := z
  small := bound s h n
  depth := d
  noFree := noFree

def nccr (third : ThirdProjective (Γ)ᵐᵒᵖ) : Order k R M where
  S := S
  sys := s
  eqn := h
  normal := n
  dim := dimension s h d
  res := r
  singular := z
  small := bound s h n
  depth := d
  third := third

theorem same (c : IsEmpty (Corner R M)) (third : ThirdProjective (Γ)ᵐᵒᵖ) :
    (modifying s h n r z d c).asOrder third = nccr s h n r z d third := rfl

theorem rebuild (A : Order k R M) :
    nccr A.sys A.eqn A.normal A.res A.singular A.depth A.third = A := rfl

theorem recover (D : Generator k R M) :
    modifying D.sys D.eqn D.normal D.res D.singular D.depth D.noFree = D := rfl

#print axioms dimension
#print axioms bound
#print axioms modifying
#print axioms nccr
#print axioms same
#print axioms rebuild
#print axioms recover
end LowPrime
end HigherReconstruction.PeifferBar.Adjoined.Modifying

