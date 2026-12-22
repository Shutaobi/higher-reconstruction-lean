import HigherReconstruction.DiagonalResidueIdeal

/-!
# The actual differential of Δ reduced modulo (z,y)

A homogeneous degree-one endomorphism equality modulo I, *before*
passing to a probe. It therefore controls composition in every degree.
-/

namespace HigherReconstruction.DiagonalResidue
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalMixed DiagonalEnd KoszulHessian

variable {k I : Type*} [Field k] [Fintype I]

def contraction (i : Option I) : slice k I 1 :=
  ⟨contract (LinearMap.proj i),by
    have h : deg 1 (factorization (LinearMap.proj i) (0 : V k I)) :=
      factorization_pi _ _ (fun _ hx => hx i) (fun _ => Mono.zero _)
    rwa [factorization,map_zero,add_zero] at h⟩

def residual (k I : Type*) [Field k] [Fintype I] : slice k I 1 :=
  (1 - ratio : Coeff k I) • contraction none

variable [DecidableEq I]

def creation (i : Option I) : slice k I 1 :=
  ⟨wedge ((period (k := k) (I := I)) • (Pi.single i 1 : V k I)),by
    have hu : Mono 2 (period (k := k) (I := I)) := Mono.single _ _ (by decide)
    have h : deg 1 (factorization 0 ((period (k := k) (I := I)) • (Pi.single i 1 : V k I))) :=
      factorization_pi _ _ (fun _ _ => Mono.zero _) (fun j => by
        rw [Pi.smul_apply,smul_eq_mul]
        simpa only [add_zero] using hu.mul (basis_zero (Coeff k I) i j))
    rw [factorization,map_zero,zero_add] at h
    exact h⟩

variable (F : MvPowerSeries I (Periodic k))

theorem expand_b :
    ((period (k := k) (I := I)) • bTuple F : V k I) =
    ∑ j : Option I, put (coefficient F j) • ((period (k := k) (I := I)) • (Pi.single j 1 : V k I)) := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [coefficient_put,mul_comm]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

def d1 : slice k I 1 := ⟨DDelta F,dDelta_degree F⟩

set_option maxHeartbeats 480000 in
theorem expand_delta :
    d1 F - residual k I =
      (∑ i : I, (z i-y i : Coeff k I) • contraction (some i)) +
      (∑ j : Option I, coefficient F j • creation j) := by
  apply Subtype.ext
  simp only [Submodule.coe_sub,Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    d1,residual,contraction,creation,DDelta,factorization,aDot,row]
  rw [Fintype.sum_option,expand_b]
  simp only [map_add,map_sum,map_smul,aTuple]
  simp only [put,IsScalarTower.algebraMap_smul]
  abel

theorem d_mod_ideal [CharZero k] (h : Nonlinear F) :
    d1 F - residual k I ∈ DiagonalPowerBoxes.cut (Periodic k) (slice k I 1)
      (Finset.univ : Finset (I ⊕ I)) 0 := by
  rw [expand_delta]
  apply Submodule.add_mem
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (coord_mem i) Submodule.mem_top
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (coefficient_mem F h i) Submodule.mem_top

#print axioms expand_delta
#print axioms d_mod_ideal
end
end HigherReconstruction.DiagonalResidue
