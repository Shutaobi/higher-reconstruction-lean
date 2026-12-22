import HigherReconstruction.FSGraph
import HigherReconstruction.D5GeoJetStage
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Algebraic extension to the formal germ is dense on every jet, without flatness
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


abbrev inc (S P B : Type u) [CommRing S] [CommRing P] [Algebra S P] [Ring B] [Algebra S B] :
    B →ₐ[S] P ⊗[S] B := includeRight

theorem inc_smul (r : S) (x : B) :
    inc S P B (r • x) = algebraMap S P r • inc S P B x := by
  rw [map_smul,IsScalarTower.algebraMap_smul]

include h in
theorem tensor_dense (B : Type u) [Ring B] [Algebra S B] :
    DenseImage J (inc S P B).toRingHom := by
  intro n y
  change ∃ x, inc S P B x - y ∈ scalar (J^n) (P ⊗[S] B)
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    refine ⟨x+y,?_⟩
    rw [map_add,add_sub_add_comm]
    exact (scalar _ _).add_mem hx hy
  | tmul r x =>
    obtain ⟨a,ha⟩ := h.dense n r
    refine ⟨a • x,?_⟩
    have e : r ⊗ₜ[S] x = r • inc S P B x := by
      rw [inc,includeRight_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [inc_smul,e,←sub_smul]
    exact scalar_smul (show algebraMap S P a - r ∈ J^n from by simpa only [neg_sub] using (J^n).neg_mem ha) _

include h in
theorem tensor_preserve (n : ℕ) {x : B} (hx : x ∈ scalar (L^n) B) :
    inc S P B x ∈ scalar (J^n) (P ⊗[S] B) := by
  rw [mem_scalar] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    rw [inc_smul]
    exact scalar_smul ((h.strict n r).mpr hr) _
  · intro a b ha hb;rw [map_add];exact (scalar _ _).add_mem ha hb

#print axioms tensor_dense
#print axioms tensor_preserve
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

