import HigherReconstruction.HWQuotient
import HigherReconstruction.HUStalk
import HigherReconstruction.HUImage
import HigherReconstruction.D5GeoPush

/-!
# Localizing the actual threefold at η = ker(readSection)
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Height.Prime FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 700000



theorem local_at {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] :
    IsLocalRing (loc P) := by
  letI : Nontrivial (loc P) := by
    refine ⟨⟨1,0,fun e => ?_⟩⟩
    have h : algebraMap A (loc P) 1 = 0 := by rwa [map_one]
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (loc P) 1).mp h
    rw [mul_one] at hs
    exact s.property (hs ▸ P.zero_mem)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro y
  obtain ⟨s,a,e⟩ := represent P y
  by_cases ha : a ∈ P
  · right
    have hs : (s:A)-a ∉ P := fun h => s.property (by
      have z := P.add_mem h ha
      rwa [sub_add_cancel] at z)
    apply isUnit_of_mul_isUnit_right (x := into P s)
    rw [mul_sub,mul_one,e,←map_sub]
    exact IsLocalization.map_units (loc P) (⟨_,hs⟩ : P.primeCompl)
  · left
    apply isUnit_of_mul_isUnit_right (x := into P s)
    rw [e]
    exact IsLocalization.map_units (loc P) (⟨_,ha⟩ : P.primeCompl)

open Chart GenericDoubleRoot Singular Section V
open MvPowerSeries (X C)
variable {K : Type u} [Field K] [CharZero K] (c : K)
attribute [local instance] p_prime

abbrev η : Ideal (Local.BaseRing c) := RingHom.ker (Local.readSection c)
theorem η_prime : (η c).IsPrime := RingHom.ker_isPrime _
attribute [local instance] η_prime

abbrev stalk := loc (η c)
abbrev base : Local.BaseRing c →+* stalk c := into (η c)
abbrev q : S K →+* Local.BaseRing c := Ideal.Quotient.mk (Local.equation c)
abbrev H : ambient c := inclusion c (H_c c)
abbrev I : Ideal (ambient c) := Ideal.span {H c}

theorem inverse_image : p c = (η c).comap (q c) := by
  ext f
  exact Iff.rfl

omit [CharZero K] in
theorem ambient_ker : I c = (RingHom.ker (q c)).map (inclusion c) := by
  rw [q,Ideal.mk_ker,Local.equation,Ideal.map_span,Set.image_singleton]

def quotientIso : (ambient c ⧸ I c) ≃+* stalk c :=
  Along.quotientIso (p c) (η c) (q c) (inverse_image c) Ideal.Quotient.mk_surjective
    (I c) (ambient_ker c)

theorem quotientIso_on (f : S K) :
    quotientIso c (Ideal.Quotient.mk _ (inclusion c f)) = base c (q c f) :=
  Along.quotientIso_on _ _ _ _ _ _ _ f

theorem local_stalk : IsLocalRing (stalk c) := local_at (η c)
attribute [local instance] local_stalk

theorem ideal_quotient :
    ((extendedPrime c).map (Ideal.Quotient.mk (I c))).map (quotientIso c).toRingHom =
      maximalIdeal (stalk c) := by
  rw [← extended (η c)]
  exact Along.quotientIso_ideal (p c) (η c) (q c) (inverse_image c) Ideal.Quotient.mk_surjective
    (I c) (ambient_ker c)

#print axioms local_at
#print axioms inverse_image
#print axioms quotientIso_on
#print axioms ideal_quotient

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

