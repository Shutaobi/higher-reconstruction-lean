import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-! Localize a genuine principal-kernel diagram. The target can be
the exact chosen chart, and the comparison is judged by its actual
readback on every original element. No domain or flatness assumption. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v w z
variable {A : Type u} {B : Type v} {L : Type w} {T : Type z}
  [CommRing A] [CommRing B] [CommRing L] [CommRing T] [Algebra A L] [Algebra B T]
  (d a : A) (f : A →+* B) [hL : IsLocalization.Away d L] [hT : IsLocalization.Away (f d) T]
  (g : L →+* T)

include hL hT in
theorem actualWallLocalizedPrincipalKernel
    (hread : ∀ p, g (algebraMap A L p) = algebraMap B T (f p))
    (hker : RingHom.ker f = Ideal.span ({a} : Set A)) :
    RingHom.ker g = Ideal.span ({algebraMap A L a} : Set L) := by
  let dc : L := algebraMap A L d
  let I : Ideal L := Ideal.span ({algebraMap A L a} : Set L)
  change RingHom.ker g = I
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx0 : g x = 0 := RingHom.mem_ker.mp hx
    obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj (S := L) d x
    have hp0 : algebraMap B T (f p) = 0 := by
      have H := congrArg g hp
      rw [map_mul, hx0, zero_mul, hread] at H
      exact H.symm
    obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq (S := T) (f d)
      (hp0.trans (map_zero (algebraMap B T)).symm)
    have hK : d^m*p ∈ RingHom.ker f := by
      apply RingHom.mem_ker.mpr
      rw [map_mul, map_pow, hm, mul_zero]
    have hMapped : algebraMap A L (d^m*p) ∈ I := by
      have H := Ideal.mem_map_of_mem (algebraMap A L) hK
      simpa only [hker, Ideal.map_span, Set.image_singleton, I] using H
    have hmS : dc^(m+n)*x = algebraMap A L (d^m*p) := by
      calc
        _ = dc^m*(x*dc^n) := by rw [pow_add]; ring
        _ = dc^m*algebraMap A L p := congrArg (fun y => dc^m*y) hp
        _ = _ := by simp only [dc,map_mul,map_pow]
    have hprod : dc^(m+n)*x ∈ I := hmS.symm ▸ hMapped
    let hU : IsUnit (dc^(m+n)) := (IsLocalization.Away.algebraMap_isUnit (S := L) d).pow (m+n)
    let ui : L := ↑(hU.unit⁻¹)
    have hpull : ui * (dc^(m+n)*x) = x := by
      calc
        _ = ui*((↑hU.unit : L)*x) := congrArg (fun y : L => ui*(y*x)) hU.unit_spec.symm
        _ = x := by dsimp only [ui]; rw [← mul_assoc,Units.inv_mul,one_mul]
    exact hpull ▸ I.mul_mem_left ui hprod
  · change Ideal.span ({algebraMap A L a} : Set L) ≤ RingHom.ker g
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    have ha : f a = 0 := RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self a)
    exact RingHom.mem_ker.mpr (by rw [hread,ha,map_zero])

#print axioms actualWallLocalizedPrincipalKernel
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
