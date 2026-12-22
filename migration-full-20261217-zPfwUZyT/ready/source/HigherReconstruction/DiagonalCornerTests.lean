import HigherReconstruction.DiagonalPointRow

/-!
# How the selected coefficient controls the full exterior word

Writing Ω for left multiplication by the top form, Ω f Ω is
aug(f ω)·Ω. The coefficient is detected in Y precisely in the row
of the z vacuum and the column of the y top form, of weight −n.
-/

namespace HigherReconstruction.DiagonalPoint
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalMixed DiagonalCurved
open DiagonalExterior DiagonalRect DiagonalResidue ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
open KoszulExteriorCone

def op (A : Type*) [CommRing A] [DecidableEq I] (s : List I) : End A I :=
  LinearMap.mulLeft (Periodic A) (word (Periodic A) s)

def peak (A I : Type*) [CommRing A] [Fintype I] : End A I :=
  LinearMap.mulLeft (Periodic A) (omegaForm (Periodic A) I)

section General
variable {A : Type*} [CommRing A]

theorem peak_eval (x : Small (Periodic A) I) :
    peak A I x = aug x • omegaForm (Periodic A) I := omega_apply x

theorem compress (f : End A I) :
    peak A I * f * peak A I = aug (f (omegaForm (Periodic A) I)) • peak A I := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply,Module.End.mul_apply,peak_eval x,map_smul,map_smul,peak_eval,
    LinearMap.smul_apply,peak_eval,smul_comm]

variable [DecidableEq I]
omit [Fintype I] in
theorem op_nil : op A ([] : List I) = 1 := by
  apply LinearMap.ext
  intro x
  exact one_mul x

omit [Fintype I] in
theorem op_cons (i : I) (s : List I) : op A (i::s) = wedge (e A i) * op A s := by
  apply LinearMap.ext
  intro x
  exact mul_assoc _ _ x

omit [Fintype I] in
theorem op_append (s t : List I) : op A (s++t) = op A s * op A t := by
  induction s with
  | nil => rw [List.nil_append,op_nil,one_mul]
  | cons i s ih => rw [List.cons_append,op_cons,ih,op_cons,mul_assoc]

theorem op_full : op A (enumeration I) = peak A I := by rw [op,full_word,peak]

end General

def Gone (f : End (Coeff k I) I) := ∀ j, test (pairFrame hb) j f = 0

theorem gone_neg {f : End (Coeff k I) I} (hf : Gone hb f) : Gone hb (-f) := by
  intro j
  rw [map_neg,hf j,neg_zero]

theorem scalar_zero (s : S k I) (hs : modI k I s = 0) (x : Bar k I) : s • x = 0 := by
  obtain ⟨y,rfl⟩ := (ideal k I).mkQ_surjective x
  change s • modI k I y = 0
  rw [← map_smul,smul_eq_mul,mul_comm,← smul_eq_mul,map_smul,hs,smul_zero]

theorem corner_kills (f : End (Coeff k I) I) (hf : read hb f = 0) :
    Gone hb (peak (Coeff k I) I * f * peak (Coeff k I) I) := by
  rw [read_apply] at hf
  intro j
  rw [compress,map_smul]
  exact scalar_zero _ hf _

def order (I : Type*) [Fintype I] : List (I ⊕ I) :=
  (enumeration I).reverse.map Sum.inl ++ (enumeration I).map Sum.inr

theorem order_nodup : (order I).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(List.Nodup.map Sum.inl_injective (List.nodup_reverse.mpr (enumeration_nodup I))),
    (List.Nodup.map Sum.inr_injective (enumeration_nodup I)),?_⟩
  intro i hi j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
  exact Sum.inl_ne_inr

theorem order_full [DecidableEq I] : (order I).toFinset = Finset.univ := by
  ext i
  simp only [List.mem_toFinset,Finset.mem_univ,iff_true,order,List.mem_append]
  cases i with
  | inl i => exact Or.inl (List.mem_map.mpr ⟨i,List.mem_reverse.mpr (enumeration_all i),rfl⟩)
  | inr i => exact Or.inr (List.mem_map.mpr ⟨i,enumeration_all i,rfl⟩)

#print axioms compress
#print axioms corner_kills
#print axioms order_nodup
#print axioms order_full
end
end HigherReconstruction.DiagonalPoint
