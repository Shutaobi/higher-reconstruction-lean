import HigherReconstruction.IHProject

/-!
# A maximal extension of the residue line is a genuine injective submodule
-/
noncomputable section
namespace HigherReconstruction.Matlis.Hull
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 35000
variable {k R D : Type u} [Field k] [CommRing R] [Algebra k R] [AddCommGroup D] [Module R D]


variable [Module.Injective R D] {z : D} {P : Submodule R D}

theorem retract (d : Maximal (Core z) P) :
    ∃ r : D →ₗ[R] P, ∀ x : P, r x.val = x := by
  obtain ⟨L,l⟩ := maximal_disjoint P
  obtain ⟨g,fix,kill⟩ := project l.1
  have left : P ≤ LinearMap.range g := fun x hx => ⟨x,fix x hx⟩
  have c : Core z (LinearMap.range g) := by
    refine ⟨left d.1.1,?_⟩
    rintro _ ⟨x,rfl⟩ nz
    obtain ⟨a,ha,e⟩ := meets l fix kill x nz
    obtain ⟨b,hb⟩ := d.1.2 _ ha e
    exact ⟨b*a,by rw [mul_smul,hb]⟩
  have right := d.2 c left
  exact ⟨g.codRestrict P (fun x => right ⟨x,rfl⟩),fun x => Subtype.ext (fix _ x.property)⟩

theorem injective (d : Maximal (Core z) P) : Module.Injective R P := by
  obtain ⟨r,hr⟩ := retract d
  constructor
  intro X Y _ _ _ _ f inj h
  obtain ⟨b,hb⟩ := Module.Injective.out f inj (P.subtype.comp h)
  refine ⟨r.comp b,fun x => ?_⟩
  rw [LinearMap.comp_apply,hb]
  exact hr _

theorem envelope [IsLocalRing R] (h : Killed (maximalIdeal R) z) :
    ∃ P : Submodule R D, Core z P ∧ Module.Injective R P := by
  obtain ⟨P,d⟩ := maximal_core h
  exact ⟨P,d.1,injective d⟩

#print axioms retract
#print axioms injective
#print axioms envelope

end HigherReconstruction.Matlis.Hull

