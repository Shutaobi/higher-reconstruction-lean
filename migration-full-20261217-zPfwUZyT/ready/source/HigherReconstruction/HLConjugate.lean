import HigherReconstruction.HLLift

/-!
# The induced action is conjugate modulo actual finite-free factors
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.StablePair
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
set_option maxHeartbeats 1400000



/-- Conjugacy on M, formulated before any matrix factorization is chosen. -/
def Intertwines (s : Slice R N P M) (c : StablePair R M N)
    (f f' : Module.End R M) : Prop :=
  ∃ g, Induces s f g ∧ ∀ x, g (c.a x) = c.a (f' x)

variable {s : Slice R N P M} {t : Slice R L Q M}
  {f f' : Module.End R M} {g' : Module.End R L}
  {c : StablePair R M N} {d : StablePair R N L}

theorem conjugate [Module.Free R P] [Module.Finite R P]
    (h : Compares s t d) (p : Intertwines s c f f') (q : Induces t f g') :
    ViaFree ((c.trans d).b.comp (g'.comp (c.trans d).a) - f') := by
  obtain ⟨g,ind,comm⟩ := p
  obtain ⟨w,hw⟩ := change_of_cover s t h ind q
  let v := c.trans d
  have gap : ViaFree (v.b.comp (g'.comp v.a) - (v.b.comp v.a)*f') := by
    refine ⟨P,inferInstance,inferInstance,inferInstance,inferInstance,
      s.i.comp c.a,v.b.comp w,fun x => ?_⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hw,comm,map_sub]
    rfl
  have e : v.b.comp (g'.comp v.a) - f' =
      (v.b.comp (g'.comp v.a) - (v.b.comp v.a)*f') +
        (v.b.comp v.a - LinearMap.id)*f' := by
    rw [sub_mul,show (LinearMap.id : Module.End R M)*f'=f' from rfl,sub_add_sub_cancel]
  exact (through_iff _).mp (e.symm ▸ Through.add ((through_iff _).mpr gap)
    (Through.right f' ((through_iff _).mpr v.ba)))

#print axioms Intertwines
#print axioms conjugate

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.StablePair

