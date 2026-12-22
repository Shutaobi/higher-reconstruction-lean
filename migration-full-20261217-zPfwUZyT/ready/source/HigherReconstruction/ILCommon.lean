import HigherReconstruction.IJActive
import HigherReconstruction.D5GeoKoszulFrame

/-!
# A single regular triple for Γ, M and End(M), hence no finite-length part of Ext¹(M,M)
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



namespace Order
variable (A : Order k R M)

include A in
theorem common :
    ∃ p q r : R, (∀ x ∈ [r,q,p], x ∈ maximalIdeal R) ∧
      Depth.Weak Γ [r,q,p] ∧ Depth.Weak M [r,q,p] ∧
      Depth.Weak (Module.End R M) [r,q,p] := by
  obtain ⟨l,hl,hm,reg,_⟩ := A.depth
  have all := Depth.Trace.retract (Depth.insert R M) _ (Depth.split_end R M) l reg
  have part := Depth.Trace.retract (LinearMap.inr R R M) (LinearMap.snd R R M) rfl l all
  match l with
  | [r,q,p] => exact ⟨p,q,r,hm,reg,part,Odd.Koszul.end_reg _ reg⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

include A in
theorem four_three {S : Type u} [CommRing S] [Algebra S R] [Module S M]
    [IsScalarTower S R M] {h : Hyp S R} {m n : ℕ} {F : Fibre.MF S h.w m n}
    (U : Fibre.Frame (h:=h) F M) : U.FourThree := by
  obtain ⟨p,q,r,mx,e,d,_⟩ := A.common
  exact U.fourThree_of_regular mx d e

variable [Module.Finite R M] [Module k M] [IsScalarTower k R M]

include A in
theorem columns :
    Depth.AtLeast R M 3 ∧ Depth.AtLeast R (Module.End R M) 3 := by
  obtain ⟨p,q,r,mx,_,d,e⟩ := A.common
  haveI := A.nonzero
  exact ⟨⟨[r,q,p],rfl,mx,Depth.Trace.regular_of_weak mx d⟩,
    ⟨[r,q,p],rfl,mx,Depth.Trace.regular_of_weak mx e⟩⟩

#print axioms common
#print axioms four_three
#print axioms columns
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

