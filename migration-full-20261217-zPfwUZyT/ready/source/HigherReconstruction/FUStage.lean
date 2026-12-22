import HigherReconstruction.FRScalar
import HigherReconstruction.D5GeoJetStage
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# A concrete algebra map from completed coefficients to each ordinary central jet
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Jets Algebra.TensorProduct
open scoped TensorProduct
universe u
variable {S P : Type u} [CommRing S] [CommRing P] [Algebra S P]
    {L : Ideal S} {J : Ideal P}
    (h : Jets.Recognizes L J (algebraMap S P))


variable (B : Type u) [Ring B] [Algebra S B] (n : ℕ)

def scalarEntry : S ⧸ L^n →+* Mod (L^n) B :=
  Ideal.Quotient.lift _ (algebraMap S (Mod (L^n) B)) (fun _ hr => scalar_zero _ hr)

def entry : P →ₐ[S] Mod (L^n) B where
  toRingHom := (scalarEntry (L:=L) B n).comp
    ((h.stage n).symm.toRingHom.comp (Ideal.Quotient.mk (J^n)))
  commutes' r := by
    change scalarEntry (L:=L) B n ((h.stage n).symm
      (Ideal.Quotient.mk _ (algebraMap S P r))) = _
    have e : Ideal.Quotient.mk _ (algebraMap S P r) = h.stage n (Ideal.Quotient.mk _ r) := rfl
    rw [e,RingEquiv.symm_apply_apply]
    rfl

theorem entry_vanish {r : P} (hr : r ∈ J^n) : entry h B n r = 0 := by
  change scalarEntry (L:=L) B n ((h.stage n).symm (Ideal.Quotient.mk _ r)) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero,map_zero]

theorem entry_commute (r : P) (x : B) :
    Commute (entry h B n r) (reduce (L^n) B x) := by
  obtain ⟨a,ha⟩ := h.dense n r
  have e := entry_vanish h B n ha
  rw [map_sub,sub_eq_zero,(entry h B n).commutes] at e
  rw [e]
  exact Algebra.commutes _ _

def readTensor : P ⊗[S] B →ₐ[S] Mod (L^n) B :=
  Algebra.TensorProduct.lift (entry h B n) (reduce (L^n) B) (entry_commute h B n)

theorem read_one (x : B) : readTensor h B n (1 ⊗ₜ[S] x) = reduce (L^n) B x := by
  rw [readTensor,lift_tmul,map_one,one_mul]

theorem read_zero {r : P} (hr : r ∈ J^n) :
    readTensor h B n (algebraMap P (P ⊗[S] B) r) = 0 := by
  change readTensor h B n (r ⊗ₜ[S] (1:B)) = 0
  rw [readTensor,lift_tmul,entry_vanish h B n hr,zero_mul]

#print axioms read_one
#print axioms read_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

