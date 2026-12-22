import HigherReconstruction.DiagonalBRTVCWOmegaCupTotalLeibniz31

/-! Actual H⁰ cycles in the literal full SY complex are closed
under the new cup. The degree −1 witnesses give, on either side,
the actual boundary after the Leibniz equation. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularHom (Limit cochain differential)
open DiagonalClasses (cycles)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCup_zero_closed31 (a : cycles (cochain k A B) 0) (b : cycles (cochain k B C) 0) :
   differential k A C 0 (boundedCupFull31 k 0 0 a.val b.val) = 0 := by
  have ha : differential k A B 0 a.val = 0 := a.property
  have hb : differential k B C 0 b.val = 0 := b.property
  have h := boundedCupFull_leibniz31 k 0 0 a.val b.val
  simp only [ha,hb,map_zero,LinearMap.zero_apply,smul_zero,add_zero] at h
  exact h

def boundedCupCycles31 (a : cycles (cochain k A B) 0) (b : cycles (cochain k B C) 0) :
    cycles (cochain k A C) 0 :=
  ⟨boundedCupFull31 k 0 0 a.val b.val,
    LinearMap.mem_ker.mpr (boundedCup_zero_closed31 k a b)⟩

private theorem omegaFullDegree_self31 (A C : BoundedCoh R) (q : ℤ) (e : q = q) :
    omegaFullDegree31 k A C e = LinearMap.id := rfl

theorem boundedCup_left_boundary_read31 (z : Limit k A B (-1)) (b : cycles (cochain k B C) 0) :
    differential k A C (-1) (boundedCupFull31 k (-1) 0 z b.val) =
      boundedCupFull31 k 0 0 (differential k A B (-1) z) b.val := by
  have hb : differential k B C 0 b.val = 0 := b.property
  have h := boundedCupFull_leibniz31 k (-1) 0 z b.val
  have hs : exteriorSign k 0 = 1 := rfl
  simp only [hb,map_zero,zero_add,omegaFullDegree_self31,LinearMap.id_apply,hs,one_smul] at h
  exact h

theorem boundedCup_right_boundary_read31 (a : cycles (cochain k A B) 0) (z : Limit k B C (-1)) :
    differential k A C (-1) (boundedCupFull31 k 0 (-1) a.val z) =
      boundedCupFull31 k 0 0 a.val (differential k B C (-1) z) := by
  have ha : differential k A B 0 a.val = 0 := a.property
  have h := boundedCupFull_leibniz31 k 0 (-1) a.val z
  simp only [ha,map_zero,LinearMap.zero_apply,smul_zero,add_zero,
    omegaFullDegree_self31,LinearMap.id_apply] at h
  exact h

#print axioms boundedCup_zero_closed31
#print axioms boundedCupCycles31
#print axioms boundedCup_left_boundary_read31
#print axioms boundedCup_right_boundary_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
