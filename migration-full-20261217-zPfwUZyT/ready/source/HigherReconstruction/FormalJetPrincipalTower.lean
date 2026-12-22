import HigherReconstruction.FormalJetPrincipalClosure
import HigherReconstruction.D5GeoAdicCriteria

/-! Literal principal-equation finite jets and completeness. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
local notation "A" => MvPowerSeries J k
local notation "𝓘" => coordIdeal k J
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 300000

abbrev Hyp (g : A) := A ⧸ Ideal.span {g}
def eqIdeal (g : A) : Ideal (Hyp g) := (coordIdeal k J).map (Ideal.Quotient.mk (Ideal.span {g}))
abbrev stage (g : A) (n : ℕ) :=
  Layer k J n ⧸ Ideal.span {cut (k:=k) 𝓘 n g}

omit [Fintype J] [DecidableEq J] in
theorem eqIdeal_pow (g : A) (n : ℕ) :
    eqIdeal g ^ n = (𝓘^n).map (Ideal.Quotient.mk (Ideal.span {g})) :=
  (Ideal.map_pow _ _ _).symm

theorem principal_complete (g : A) : IsAdicComplete (eqIdeal g) (Hyp g) := by
  letI : IsAdicComplete 𝓘 A := coordinate_adic_complete
  refine { toIsPrecomplete := HigherReconstruction.D5Contact.Formal.Geometry.Jets.precomplete_quotient _ Ideal.Quotient.mk_surjective
           toIsHausdorff := ?_ }
  constructor
  intro x h
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine Ideal.Quotient.eq_zero_iff_mem.mpr (principal_closed (f:=f) ?_)
  intro n
  have hn := h n
  rw [SModEq.sub_mem,Algebra.id.smul_eq_mul,Ideal.mul_top,sub_zero,eqIdeal_pow] at hn
  obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hn
  exact Submodule.mem_sup.mpr ⟨f-a,Ideal.Quotient.eq.mp he.symm,a,ha,sub_add_cancel _ _⟩

def stageIso (g : A) (n : ℕ) : Quot (eqIdeal g) n ≃ₐ[k] stage g n := by
  let p : Ideal (Layer k J n) := Ideal.span {cut (k:=k) 𝓘 n g}
  have hp : p = (Ideal.span {g}).map (Ideal.Quotient.mkₐ k (𝓘^n)) := by
    rw [Ideal.map_span,Set.image_singleton]
    rfl
  exact ((Ideal.quotientEquivAlgOfEq (R₁:=k) (eqIdeal_pow g n)).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ k (Ideal.span {g}) (𝓘^n)).trans
      ((Ideal.quotientEquivAlgOfEq (R₁:=k) (sup_comm _ _)).trans
        (DoubleQuot.quotQuotEquivQuotSupₐ k (𝓘^n) (Ideal.span {g})).symm))).trans
    (Ideal.quotientEquivAlgOfEq (R₁:=k) hp.symm)

#print axioms principal_complete
#print axioms stageIso
end HigherReconstruction.ContactDescent.Disk
