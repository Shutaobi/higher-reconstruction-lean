import HigherReconstruction.FUDense
import HigherReconstruction.FRScalar

/-!
# Scalar extension along a split ring quotient: exact kernel without flatness
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Jets Algebra.TensorProduct
open scoped TensorProduct
universe u
variable {S P : Type u} [CommRing S] [CommRing P] [Algebra S P]
    {L : Ideal S} {J : Ideal P}
    {B : Type u} [Ring B] [Algebra S B]
    (h : Jets.Recognizes L J (algebraMap S P))


variable (σ : P →+* S) (rσ : ∀ a, algebraMap S P (σ a) = a)
    (kL : ∀ r, algebraMap S P r = 0 ↔ r ∈ L)

include rσ in
theorem inc_onto : Function.Surjective (inc S P B) := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add _ _ _⟩
  | tmul a x =>
    refine ⟨σ a • x,?_⟩
    rw [inc_smul,rσ,inc,includeRight_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

variable (B) in
def residueEntry : P →ₐ[S] Mod L B where
  toRingHom := (algebraMap S (Mod L B)).comp σ
  commutes' r := by
    change algebraMap S (Mod L B) (σ (algebraMap S P r)) = _
    rw [←sub_eq_zero,←map_sub]
    exact scalar_zero _ ((kL _).mp (by rw [map_sub,rσ,sub_self]))

include rσ kL in
theorem inc_zero (x : B) : inc S P B x = 0 ↔ x ∈ scalar L B := by
  constructor
  · intro hx
    let f := Algebra.TensorProduct.lift (residueEntry (B:=B) σ rσ kL) (reduce L B)
      (fun a y => Algebra.commutes (σ a) (reduce L B y))
    rw [←reduce_zero]
    have e := congrArg f hx
    rw [map_zero] at e
    change Algebra.TensorProduct.lift _ _ _ (1 ⊗ₜ[S] x) = _ at e
    rwa [lift_tmul,map_one,one_mul] at e
  · intro hx
    rw [mem_scalar] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _
      rw [inc_smul,(kL _).mpr hr,zero_smul]
    · intro a b ha hb;rw [map_add,ha,hb,zero_add]

theorem single_scalar (t : S) (x : B) :
    x ∈ scalar (Ideal.span {t}) B ↔ ∃ y : B, x = t • y := by
  refine ⟨fun hx => ?_,?_⟩
  · rw [mem_scalar] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr z _
      obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨v • z,mul_smul _ _ _⟩
    · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨u+v,(smul_add _ _ _).symm⟩
  · rintro ⟨y,rfl⟩
    exact scalar_smul (Ideal.subset_span (Set.mem_singleton _)) y

#print axioms inc_onto
#print axioms inc_zero
#print axioms single_scalar
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

