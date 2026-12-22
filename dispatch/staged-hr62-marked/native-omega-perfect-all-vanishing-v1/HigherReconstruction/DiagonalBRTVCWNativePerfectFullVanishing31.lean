import HigherReconstruction.DiagonalBRTVCWNativePerfectFullEpsilon31

/-! Genuine vanishing of all full SY cohomology from a native-perfect
source, under the identical named Chen--Wang input already used for
the identity ε. Cofinality chooses a closed representative beyond the
actual finite-stage vanishing threshold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom

open BoundedCoh (nativePerfectK31)
open DiagonalClasses (H cycles cls cls_eq onH)
open DiagonalEnriched (boundaries boundary_at)
open BoundedSingularStageComplex (stageComplex)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable (A B : BoundedCoh R)

theorem nativePerfect_full_H_eq_zero31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (hA : nativePerfectK31 R A) (q : ℤ) (x : H (cochain k A B) (q+1)) : x = 0 := by
  obtain ⟨N,hN⟩ := nativePerfect_omega_eventual_H31 k R hCW A B hA q
  obtain ⟨t,ht,a,ha⟩ := cofinalH31 k A B (q+1) N x
  letI : Subsingleton (H (stageComplex k A B t) (q+1)) := hN t ht
  have h0 : a = 0 := Subsingleton.elim _ _
  rw [← ha,h0,map_zero]

theorem nativePerfect_full_cycle_boundary31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (hA : nativePerfectK31 R A) (q : ℤ) (x : Limit k A B (q+1))
    (hx : differential k A B (q+1) x = 0) :
    ∃ w : Limit k A B q, differential k A B q w = x := by
  let D := cochain k A B
  let a : cycles D (q+1) := ⟨x,hx⟩
  have hc : cls D (q+1) a = 0 := nativePerfect_full_H_eq_zero31 k R A B hCW hA q _
  have hc' : cls D (q+1) a = cls D (q+1) 0 := hc.trans (map_zero _).symm
  have hb := (cls_eq a 0).1 hc'
  change x - 0 ∈ boundaries D (q+1) at hb
  rw [sub_zero] at hb
  exact (boundary_at (D:=D) (n:=q) x).1 hb

#print axioms nativePerfect_full_H_eq_zero31
#print axioms nativePerfect_full_cycle_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
end
