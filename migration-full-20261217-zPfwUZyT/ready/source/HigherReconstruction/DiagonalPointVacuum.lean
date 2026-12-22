import HigherReconstruction.DiagonalOrdinaryOrigin

/-!
# The simultaneous kernel of all contractions is exactly the vacuum line
The projector is the ordered product of ιᵢ εᵢ, independent of the chosen
order once it contains all indices.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000

abbrev Fock (A I : Type*) [CommRing A] := Ext (Periodic A) (I → Periodic A)
abbrev raise (A : Type*) [CommRing A] (i : I) := wedge (R:=Periodic A) (e A i)
abbrev lower (A : Type*) [CommRing A] (i : I) := c A i

theorem car (i j : I) (x : Fock A I) :
    lower A i (raise A j x) + raise A j (lower A i x) = if i = j then x else 0 := by
  have he := DFunLike.congr_fun
    (basicCAR (LinearMap.proj i : Module.Dual (Periodic A) (I → Periodic A)) (e A j)) x
  rw [scalar_apply,LinearMap.proj_apply] at he
  refine he.trans ?_
  by_cases h : i = j
  · subst i; simp [e]
  · simp [e,h]

theorem cancel (i : I) (x : Fock A I) :
    lower A i (raise A i x) + raise A i (lower A i x) = x :=
  (car i i _).trans (if_pos rfl)

theorem cross {i j : I} (h : i ≠ j) (x : Fock A I) :
    lower A i (raise A j x) = -raise A j (lower A i x) :=
  eq_neg_of_add_eq_zero_left ((car i j x).trans (if_neg h))

theorem anti (i j : I) (x : Fock A I) :
    raise A i (raise A j x) = -raise A j (raise A i x) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun
    (wedge_anticommutes (R:=Periodic A) (e A i) (e A j)) x)

omit [DecidableEq I] in
theorem lower_one (i : I) : lower A i (1 : Fock A I) = 0 := by
  exact CliffordAlgebra.contractLeft_one 0 (LinearMap.proj i : Module.Dual (Periodic A) (I → Periodic A))

def pack (A : Type*) [CommRing A] (t : List I) : End A I :=
  (t.map (fun i => lower A i * raise A i)).prod

theorem cons (i : I) (t : List I) (x : Fock A I) :
    pack A (i::t) x = lower A i (raise A i (pack A t x)) := rfl

theorem fixed (t : List I) {x : Fock A I} (h : ∀ i, lower A i x = 0) : pack A t x = x := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [cons,ih,← add_zero (lower _ _ _),← map_zero (raise A i),← h i,cancel]

theorem pack_raise (i : I) (t : List I) (x : Fock A I) :
    pack A t (raise A i x) = if i ∈ t then 0 else raise A i (pack A t x) := by
  induction t with
  | nil => rw [if_neg List.not_mem_nil]; rfl
  | cons j t ih =>
    rw [cons,ih]
    by_cases a : i ∈ t
    · rw [if_pos a,if_pos (List.mem_cons_of_mem _ a),map_zero,map_zero]
    rw [if_neg a]
    by_cases d : i = j
    · subst j
      rw [if_pos List.mem_cons_self]
      have e : raise A i (raise A i (pack A t x)) = 0 :=
        DFunLike.congr_fun (wedge_sq (R:=Periodic A) (e A i)) _
      rw [e,map_zero]
    · rw [if_neg (by simp [d,a]),cons,anti,map_neg,cross (Ne.symm d),neg_neg]

variable [Fintype I]
theorem project (t : List I) (h : ∀ i, i ∈ t) (x : Fock A I) :
    pack A t x = aug x • (1 : Fock A I) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,fixed t lower_one]
    rfl
  | add x y hx hy => rw [map_add,hx,hy,map_add,add_smul]
  | ι_mul x v _ =>
    change pack A t (ExteriorAlgebra.ι (Periodic A) v * x) =
      aug (ExteriorAlgebra.ι (Periodic A) v * x) • (1 : Fock A I)
    rw [map_mul aug,aug_ι,zero_mul,zero_smul]
    rw [← (Pi.basisFun (Periodic A) I).sum_repr v,map_sum,Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,smul_mul_assoc,map_smul,Pi.basisFun_apply]
    change _ • pack A t (raise A i x) = _
    rw [pack_raise,if_pos (h i),smul_zero]

theorem vacuum_line {x : Fock A I} (h : ∀ i, lower A i x = 0) :
    x = aug x • (1 : Fock A I) :=
  (fixed Finset.univ.toList h).symm.trans (project _ (by simp) x)

#print axioms pack_raise
#print axioms vacuum_line
end HigherReconstruction.PointRecovery.Corner
end
