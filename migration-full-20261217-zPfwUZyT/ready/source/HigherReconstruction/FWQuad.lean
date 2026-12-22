import HigherReconstruction.FWGrade

/-!
# Quadratic expressions drop their scalar vertex contribution on the associated graded
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open Edge Vanish
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R} (D : Diagram b B)


def Quadratic (F : Module.End R (Gr D)) (a : B) : Prop :=
  ∀ x : Seq D, ∃ y : Seq D, F (cls D x) = cls D y ∧ y 0 = 0 ∧ y 1 = 0 ∧
    ∀ n, (y (n+2) : B) = a * (x n : B)

theorem pair (a h : Edge) : Quadratic D (arrow D a * arrow D h) (D.X a * D.X h) := by
  intro x
  refine ⟨rise D a (rise D h x),rfl,rfl,?_,fun _ => (mul_assoc _ _ _).symm⟩
  apply Subtype.ext
  exact mul_zero _

namespace Quadratic
variable {D} {F G : Module.End R (Gr D)} {a b' : B}

theorem add (hf : Quadratic D F a) (hg : Quadratic D G b') :
    Quadratic D (F+G) (a+b') := by
  intro x
  obtain ⟨y,e,e₀,e₁,ey⟩ := hf x
  obtain ⟨z,g,g₀,g₁,ez⟩ := hg x
  refine ⟨y+z,?_,?_,?_,?_⟩
  · rw [LinearMap.add_apply,e,g,map_add]
  · rw [Pi.add_apply,e₀,g₀,add_zero]
  · rw [Pi.add_apply,e₁,g₁,add_zero]
  · intro n;rw [Pi.add_apply,Submodule.coe_add,ey,ez,add_mul]

theorem sub (hf : Quadratic D F a) (hg : Quadratic D G b') :
    Quadratic D (F-G) (a-b') := by
  intro x
  obtain ⟨y,e,e₀,e₁,ey⟩ := hf x
  obtain ⟨z,g,g₀,g₁,ez⟩ := hg x
  refine ⟨y-z,?_,?_,?_,?_⟩
  · rw [LinearMap.sub_apply,e,g,map_sub]
  · rw [Pi.sub_apply,e₀,g₀,sub_zero]
  · rw [Pi.sub_apply,e₁,g₁,sub_zero]
  · intro n;rw [Pi.sub_apply,Submodule.coe_sub,ey,ez,sub_mul]

theorem lower (h : Quadratic D F a) {r : R} {i : V} (e : a = r • D.E i) : F = 0 := by
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := (previous D).mkQ_surjective u
  obtain ⟨y,ey,z₀,z₁,eq⟩ := h x
  rw [LinearMap.zero_apply]
  change F (cls D x) = 0
  rw [ey]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨z₀,?_⟩
  intro n
  cases n with
  | zero => rw [z₁];exact Submodule.zero_mem _
  | succ n =>
    rw [eq,e,smul_mul_assoc]
    exact mono D (Nat.le_succ n) ((layer D n).smul_mem _ (fix D _ (x n).property))

end Quadratic
#print axioms Quadratic.lower
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length

