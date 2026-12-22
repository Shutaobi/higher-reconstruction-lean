import HigherReconstruction.HUInvert

/-!
# Localizing a quotient along the exact inverse-image prime
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Height.Prime FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 700000



namespace Along
variable {A B : Type u} [CommRing A] [CommRing B] (P : Ideal A) (Q : Ideal B)
  [P.IsPrime] [Q.IsPrime] (π : A →+* B) (up : P = Q.comap π)

include up in
theorem units (s : P.primeCompl) :
    IsUnit (((into Q).comp π) s) := by
  have h : π s ∉ Q := by
    change (s:A) ∉ Q.comap π
    rw [←up];exact s.property
  exact IsLocalization.map_units (loc Q) (⟨π s,h⟩ : Q.primeCompl)

def link : loc P →+* loc Q := IsLocalization.lift (units P Q π up)

theorem link_base (a : A) : link P Q π up (into P a) = into Q (π a) :=
  IsLocalization.lift_eq (units P Q π up) a

variable (onto : Function.Surjective π)
include onto

theorem link_surj : Function.Surjective (link P Q π up) := by
  intro y
  obtain ⟨s,b,e⟩ := represent Q y
  obtain ⟨a,ha⟩ := onto b
  obtain ⟨r,hr⟩ := onto s
  have hn : r ∉ P := by rw [up,Ideal.mem_comap,hr];exact s.property
  obtain ⟨w,hw⟩ := (IsLocalization.map_units (loc P) (⟨r,hn⟩ : P.primeCompl)).exists_right_inv
  change into P r * w = 1 at hw
  refine ⟨w*into P a,?_⟩
  apply (IsLocalization.map_units (loc Q) s).mul_left_cancel
  change into Q s * _ = into Q s * _
  rw [e,←hr,←link_base P Q π up,← map_mul,←mul_assoc,hw,one_mul,link_base,ha]

theorem link_zero_base (a : A) :
    link P Q π up (into P a) = 0 ↔ into P a ∈ (RingHom.ker π).map (into P) := by
  rw [link_base,mem]
  change algebraMap B (loc Q) (π a) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff Q.primeCompl (loc Q)]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨r,hr⟩ := onto s
    have hn : r ∉ P := by rw [up,Ideal.mem_comap,hr];exact s.property
    exact ⟨r,hn,by rw [RingHom.mem_ker,map_mul,hr,hs]⟩
  · rintro ⟨r,hn,h⟩
    rw [up,Ideal.mem_comap] at hn
    rw [RingHom.mem_ker,map_mul] at h
    exact ⟨⟨_,hn⟩,h⟩

theorem link_ker : RingHom.ker (link P Q π up) = (RingHom.ker π).map (into P) := by
  ext x
  obtain ⟨s,a,e⟩ := represent P x
  have u : IsUnit (into P s) := IsLocalization.map_units (loc P) s
  rw [←cancel_unit _ u,←cancel_unit ((RingHom.ker π).map (into P)) u,e,RingHom.mem_ker]
  exact link_zero_base P Q π up onto a

#print axioms link_surj
#print axioms link_ker
end Along

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

