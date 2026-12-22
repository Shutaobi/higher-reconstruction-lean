import HigherReconstruction.PeifferJetBound
import HigherReconstruction.ContactSeriesComplete

/-! # Finite affine coordinates for all commutative formal-disk jets
The row index Fin d does not depend on the field (or its universe). -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
namespace Disk
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
  {n : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


abbrev Layer (k : Type u) (J : Type v) [Field k] (n : ℕ) := Quot (coordIdeal k J) n
abbrev Terms (J : Type v) (n : ℕ) := {d : J →₀ ℕ // d.degree < n}

instance termsFinite (J : Type v) [Fintype J] (n : ℕ) : Finite (Terms J n) :=
  Set.finite_coe_iff.mpr ((Finsupp.finite_of_degree_le n).subset
    (fun _ h => Nat.le_of_lt h))

instance termsFintype (J : Type v) [Fintype J] (n : ℕ) : Fintype (Terms J n) :=
  Fintype.ofFinite _

abbrev Axis (J : Type v) [Fintype J] (n : ℕ) := Fin (Fintype.card (Terms J n))
def idx (J : Type v) [Fintype J] (n : ℕ) : Axis J n ≃ Terms J n :=
  (Fintype.equivFin (Terms J n)).symm

theorem prime : (coordIdeal k J).IsPrime := by
  have eq : coordIdeal k J = RingHom.ker (constantCoeff (σ:=J) (R:=k)) := by
    ext f
    rw [RingHom.mem_ker]
    exact ⟨coordIdeal_const_zero,fun h => by
      simpa only [pow_one] using order_coordIdeal (n:=1) (f:=f) (by simpa using order_one_le_of_const_zero f h)⟩
  rw [eq]
  exact RingHom.ker_isPrime _

def entry (n : ℕ) (f : MvPowerSeries J k) (i : Axis J n) : k :=
  coeff (idx J n i).val f

theorem entries_zero (f : MvPowerSeries J k) :
    cut (k:=k) (coordIdeal k J) n f = 0 ↔ ∀ i, entry n f i = 0 := by
  rw [cut_zero,coord_mem_pow_iff]
  constructor
  · intro h i
    apply coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast (idx J n i).property) h
  · intro h
    apply nat_le_order
    intro d hd
    obtain ⟨i,hi⟩ := (idx J n).surjective ⟨d,hd⟩
    specialize h i
    unfold entry at h
    rwa [hi] at h

def coeffs (k : Type u) (J : Type v) [Field k] [Fintype J] [DecidableEq J] (n : ℕ) :
    Layer k J n →ₗ[k] Axis J n → k :=
  let c := cut (k:=k) (coordIdeal k J) n
  let s := cut_surjective (k:=k) (n:=n) (coordIdeal k J)
  let f := fun y : Layer k J n => entry n (Function.surjInv s y)
  have reduce (x : MvPowerSeries J k) : f (c x) = entry n x := by
    apply funext
    intro i
    have eq : c (Function.surjInv s (c x) - x) = 0 := by
      rw [map_sub,Function.surjInv_eq s,sub_self]
    have h := (entries_zero _).mp eq i
    unfold entry at h
    rw [map_sub,sub_eq_zero] at h
    exact h
  { toFun := f
    map_add' := by
      intro x y
      obtain ⟨x,rfl⟩ := s x
      obtain ⟨y,rfl⟩ := s y
      rw [← map_add,reduce,reduce,reduce]
      exact funext (fun i => map_add _ _ _)
    map_smul' := by
      intro t x
      obtain ⟨x,rfl⟩ := s x
      rw [← map_smul,reduce,reduce]
      exact funext (fun i => MvPowerSeries.coeff_smul _ _ _) }

theorem coeffs_cut (f : MvPowerSeries J k) :
    coeffs k J n (cut (k:=k) (coordIdeal k J) n f) = entry n f := by
  have eq := Function.surjInv_eq (cut_surjective (k:=k) (n:=n) (coordIdeal k J))
    (cut (k:=k) (coordIdeal k J) n f)
  have h := (entries_zero (_-f)).mp ((map_sub _ _ _).trans (sub_eq_zero.mpr eq))
  funext i
  specialize h i
  unfold entry at h
  rw [map_sub,sub_eq_zero] at h
  exact h

theorem coeffs_bijective : Function.Bijective (coeffs k J n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨f,rfl⟩ := cut_surjective (k:=k) (coordIdeal k J) x
    rw [coeffs_cut,entries_zero]
    exact fun h i => congrFun h i
  · intro y
    let f : MvPowerSeries J k := fun d => if hd : d.degree < n then
        y ((idx J n).symm ⟨d,hd⟩) else 0
    refine ⟨cut (k:=k) _ n f,?_⟩
    rw [coeffs_cut]
    funext i
    change f (idx J n i).val = y i
    simp only [f,dif_pos (idx J n i).property,Subtype.coe_eta,Equiv.symm_apply_apply]

def basis (k : Type u) (J : Type v) [Field k] [Fintype J] [DecidableEq J] (n : ℕ) :
    Module.Basis (Axis J n) k (Layer k J n) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ coeffs_bijective)

theorem basis_rep (f : MvPowerSeries J k) (i : Axis J n) :
    (basis k J n).repr (cut (k:=k) (coordIdeal k J) n f) i = entry n f i := by
  have h := congrFun (coeffs_cut (n:=n) f) i
  change Module.Basis.equivFun (basis k J n) _ _ = _
  rw [basis,Module.Basis.equivFun_ofEquivFun]
  exact h

#print axioms basis_rep
end Disk
end HigherReconstruction.ContactDescent

