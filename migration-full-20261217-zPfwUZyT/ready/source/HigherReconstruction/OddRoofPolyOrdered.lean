import Mathlib.RingTheory.AlgebraTower
import HigherReconstruction.OddRoofPolyPath
import HigherReconstruction.HHBarMonoBasis
/-! A finite exterior basis whose orientation is inherited from the
actual ordering of the Schouten coordinates. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
open Finset MvPowerSeries
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
variable {k I : Type} [Field k] 
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000


variable (z : Labels I)

def rel (i j : I) : Prop := z (some i) ≤ z (some j)
instance : DecidableRel (rel z) := fun i j => inferInstanceAs (Decidable (z (some i) ≤ z (some j)))
instance : IsTrans I (rel z) := ⟨fun _ _ _ h g => Nat.le_trans h g⟩
instance : IsAntisymm I (rel z) :=
  ⟨fun _ _ h g => Option.some.inj (z.injective (Nat.le_antisymm h g))⟩
instance : IsTotal I (rel z) := ⟨fun _ _ => Nat.le_total _ _⟩

variable [DecidableEq I]

theorem theta_neg (i j : I) : HigherReconstruction.Characteristic.K.HExt.theta k i * HigherReconstruction.Characteristic.K.HExt.theta k j = -(HigherReconstruction.Characteristic.K.HExt.theta k j * HigherReconstruction.Characteristic.K.HExt.theta k i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

theorem theta_square (i : I) : HigherReconstruction.Characteristic.K.HExt.theta k i * HigherReconstruction.Characteristic.K.HExt.theta k i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

variable [Fintype I]

theorem repeated {i : I} {l : List I} (h : i ∈ l) : HigherReconstruction.Characteristic.K.HExt.theta k i * wedge k l = 0 := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    rw [wedge_cons,← mul_assoc]
    rcases List.mem_cons.mp h with e|e
    · subst j
      rw [theta_square,zero_mul]
    rw [theta_neg,neg_mul,mul_assoc,ih e,mul_zero,neg_zero]

theorem distinct {l : List I} (h : wedge k l ≠ 0) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    rw [wedge_cons] at h
    exact List.nodup_cons.mpr ⟨fun hi => h (repeated hi),ih (right_ne_zero_of_mul h)⟩

theorem exchange {l t : List I} (h : l.Perm t) :
    wedge k l = wedge k t ∨ wedge k l = -wedge k t := by
  induction h with
  | nil => exact Or.inl rfl
  | cons i _ ih =>
    rw [wedge_cons,wedge_cons]
    rcases ih with e|e
    · exact Or.inl (by rw [e])
    exact Or.inr (by rw [e,mul_neg])
  | swap i j l =>
    right
    rw [wedge_cons,wedge_cons,wedge_cons,wedge_cons,← mul_assoc,← mul_assoc,
      theta_neg,neg_mul]
  | trans _ _ ih jh =>
    rcases ih with e|e <;> rcases jh with f|f <;> rw [e,f] <;> simp

def vector (k : Type) [Field k] (s : Finset I) : Exterior k I := wedge k (s.sort (rel z))

omit [Fintype I] in
theorem vector_unit : vector z k ∅ = 1 := by rw [vector,sort_empty];rfl

theorem vector_slot (s : Finset I) : vector z k s ∈ exactX k I s.card :=
  by simpa only [vector,Finset.length_sort] using in_exact (k:=k) (s.sort (rel z))

theorem straight {l : List I} (h : wedge k l ≠ 0) :
    wedge k l = vector z k l.toFinset ∨ wedge k l = -vector z k l.toFinset :=
  exchange (((Finset.sort_perm_toList (rel z) _).trans (List.toFinset_toList (distinct h))).symm)

#print axioms theta_neg
#print axioms repeated
#print axioms distinct
#print axioms exchange
#print axioms vector_slot
#print axioms straight

def assemble (k : Type) [Field k] :
    (Finset I → Periodic k) →ₗ[Periodic k] Exterior k I :=
  (Pi.basisFun (Periodic k) (Finset I)).constr (Periodic k) (vector z k)

theorem assemble_at (s : Finset I) :
    assemble z k (Pi.single s 1) = vector z k s := by
  rw [assemble,← Pi.basisFun_apply,Module.Basis.constr_basis]

theorem spans_words (l : List I) : wedge k l ∈ LinearMap.range (assemble z k) := by
  by_cases h : wedge k l = 0
  · rw [h]; exact Submodule.zero_mem _
  rcases straight z h with e|e
  · exact ⟨_,(assemble_at z _).trans e.symm⟩
  · rw [e]
    apply Submodule.neg_mem
    exact ⟨_,assemble_at z _⟩

variable [CharZero k]

theorem onto : Function.Surjective (assemble z k) := by
  intro x
  change x ∈ LinearMap.range (assemble z k)
  refine (evenLayers k I).all (fun u => u ∈ LinearMap.range (assemble z k)) x
    ?_ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
  intro a u hu
  exact exact_induction (fun v => v ∈ LinearMap.range (assemble z k))
    (show u ∈ exactX k I a from hu) (fun w _ => spans_words z w)
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun r _ => Submodule.smul_mem _ r)

theorem injective : Function.Injective (assemble z k) :=
  injective_of_equal_basis_card (Pi.basisFun (Periodic k) (Finset I))
    (exteriorPiBasis (Periodic k) I) (by rw [card_idx,Fintype.card_finset])
    (assemble z k) (onto z)

def ordered (k : Type) [Field k] [CharZero k] :
    Module.Basis (Finset I) (Periodic k) (Exterior k I) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (assemble z k)
    ⟨injective z,onto z⟩).symm

theorem ordered_eq (s : Finset I) : ordered z k s = vector z k s := by
  rw [ordered,Module.Basis.coe_ofEquivFun]
  exact assemble_at z _

def joint (k : Type) [Field k] [CharZero k] :
    Module.Basis (ℤ × Finset I) k (Exterior k I) :=
  (Finsupp.basisSingleOne : Module.Basis ℤ k (Periodic k)).smulTower (ordered z k)

theorem joint_eq (b : ℤ × Finset I) : joint z k b = period k b.1 • vector z k b.2 := by
  rw [joint,Module.Basis.smulTower_apply,ordered_eq]
  rfl

theorem joint_unit (r : ℤ) : joint z k (r,∅) = period k r • (1 : Exterior k I) := by
  rw [joint_eq,vector_unit]

theorem joint_total (b : ℤ × Finset I) : joint z k b ∈ piece k I (2*b.1+b.2.card) := by
  rw [joint_eq]
  apply shift_piece
  simpa only [vector,Finset.length_sort] using wedge_degree (k:=k) (b.2.sort (rel z))

theorem joint_width (b : ℤ × Finset I) : joint z k b ∈ exactX k I b.2.card := by
  rw [joint_eq]
  exact over _ (vector_slot z _)

#print axioms spans_words
#print axioms onto
#print axioms injective
#print axioms ordered_eq
#print axioms joint_eq
#print axioms joint_unit
#print axioms joint_total
#print axioms joint_width
end HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
