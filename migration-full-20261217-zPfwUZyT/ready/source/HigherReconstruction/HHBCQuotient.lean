import HigherReconstruction.HHLinearNormal
/-! Passing from lifting cycles and reflecting null homotopies to the
literal quotient linear map on cohomology, independent of any algebra. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.HHArityCone
universe u v w
theorem bijective_onH {k : Type u} [Field k]
    {V : LinearSystem.{u,v} k} {W : LinearSystem.{u,w} k}
    (F : V.Hom W) (p : ℤ)
    (full : ∀ g, W.d (p+1) g = 0 →
      ∃ f, V.d (p+1) f = 0 ∧ ∃ b, W.d p b = g - F.app (p+1) f)
    (faithful : ∀ f, V.d (p+1) f = 0 →
      (∃ b, W.d p b = F.app (p+1) f) → ∃ b, V.d p b = f) :
    Function.Bijective (F.onH p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ f =>
      intro e
      change (Submodule.Quotient.mk (F.cycles p f) : W.H p) = 0 at e
      obtain ⟨b,hb⟩ := Submodule.Quotient.mk_eq_zero _ |>.mp e
      obtain ⟨a,ha⟩ := faithful f.val (LinearMap.mem_ker.mp f.property)
        ⟨b,congrArg Subtype.val hb⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,Subtype.ext ha⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ g =>
      obtain ⟨f,hf,b,hb⟩ := full g.val (LinearMap.mem_ker.mp g.property)
      let z : LinearMap.ker (V.d (p+1)) := ⟨f,LinearMap.mem_ker.mpr hf⟩
      refine ⟨Submodule.Quotient.mk z,?_⟩
      symm
      change (Submodule.Quotient.mk g : W.H p) = Submodule.Quotient.mk (F.cycles p z)
      exact (Submodule.Quotient.eq _).mpr ⟨b,Subtype.ext hb⟩

#print axioms bijective_onH
end HigherReconstruction.PeifferBar.NCCR.BCL
end
