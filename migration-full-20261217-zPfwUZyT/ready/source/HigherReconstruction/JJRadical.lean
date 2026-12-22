import HigherReconstruction.GZAdicCofinal
import HigherReconstruction.PeifferStable

/-!
# §7.4 exact Jacobson kernel from coordinatewise unit detection
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 85000
variable {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)
local notation "𝔪" => maximalIdeal R
local notation "ϵ" => ((1:R),(0:M))

open PCDual.GZ.AdicRadical
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {I : Type*} (p : A →ₐ[k] (I → k))

theorem radical_killed {x : A} (hx : x ∈ radical A) : p x = 0 := by
  ext i
  let χ := (Pi.evalAlgHom k (fun _ : I => k) i).comp p
  change χ x = 0
  by_contra ne
  let y := algebraMap k A (-(χ x)⁻¹)
  have cancel : χ y * χ x + 1 = 0 := by
    rw [show χ y = -(χ x)⁻¹ from χ.commutes _,neg_mul,inv_mul_cancel₀ ne,neg_add_cancel]
  obtain ⟨z,hz⟩ := (TwoSidedIdeal.mem_jacobson_iff.mp (TwoSidedIdeal.mem_asIdeal.mp hx)) y
  rw [TwoSidedIdeal.mem_bot,mul_assoc,←mul_add_one] at hz
  have e := congrArg χ hz
  rw [map_sub,map_mul,map_add,map_mul,map_one,map_zero,cancel,mul_zero,zero_sub,neg_eq_zero] at e
  exact one_ne_zero e

variable (detect : ∀ x : A, (∀ i, p x i ≠ 0) → IsUnit x)

include detect in
theorem ker_radical (x : A) : p x = 0 ↔ x ∈ radical A := by
  refine ⟨fun hx => ?_,radical_killed p⟩
  apply TwoSidedIdeal.mem_asIdeal.mpr
  rw [TwoSidedIdeal.mem_jacobson_iff]
  intro y
  have b : IsUnit (y*x+1) := detect _ (fun i => by
    rw [map_add,map_mul,hx,mul_zero,zero_add,map_one]
    exact one_ne_zero)
  obtain ⟨w,hw⟩ := b.exists_left_inv
  exact ⟨w,by rw [TwoSidedIdeal.mem_bot,mul_assoc,←mul_add_one,hw,sub_self]⟩

variable (onto : Function.Surjective p)

/-- The quotient coordinates are fixed by the map, rather than chosen
up to permutation after the ordinary algebra has been replaced. -/
def coordinates : (A ⧸ radical A) ≃ₐ[k] (I → k) := by
  let f := Ideal.Quotient.liftₐ (radical A) p (fun _ h => radical_killed p h)
  refine AlgEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    intro eq
    change p x = p y at eq
    rw [Ideal.Quotient.eq,←ker_radical p detect,map_sub,eq,sub_self]
  · intro z
    obtain ⟨x,rfl⟩ := onto z
    exact ⟨Ideal.Quotient.mk _ x,rfl⟩

theorem read_mk (x : A) : coordinates p detect onto (Ideal.Quotient.mk _ x) = p x := rfl

#print axioms radical_killed
#print axioms ker_radical
#print axioms coordinates
#print axioms read_mk
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

