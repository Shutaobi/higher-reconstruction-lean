import HigherReconstruction.DiagonalBRTVCWBoundedOmegaObject
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! The actual Ω^t of a degree-zero stalk is concentrated in degree -t.
Its literal ordinary Hom from a bounded complex P is zero in degrees
q with -t-q below P's lower bound. Projectivity will be needed when that
ordinary Hom is compared to the Yoneda Hom, not for this elementary
support claim. No finiteness is imposed on the terms of Ω^t. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
open scoped TensorProduct
open StalkBounded (object)
open BoundedOmegaObject (omegaComplex base)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private theorem tensorZeroFromBase {M : Coh R} (hz : ∀ x : M.M, x = 0) :
    ∀ (t : ℕ) (x : stage k M t), x = 0
  | 0, x => hz x
  | t+1, x => by
    refine TensorProduct.induction_on x rfl ?_ ?_
    · intro a b
      rw [tensorZeroFromBase hz t b, TensorProduct.tmul_zero]
    · intro a b ha hb
      rw [ha, hb, zero_add]

private theorem base_eq31 (j : ℤ) (t : ℕ) : base j t = j + (t : ℤ) := by
  cases t with
  | zero => exact (add_zero j).symm
  | succ t => rfl

theorem omegaStalk_off_degree31 (T : Coh R) (t : ℕ) (j : ℤ)
    (hj : j + (t : ℤ) ≠ 0) (x : (omegaComplex k (object T) t).X j) : x = 0 := by
  have hbase : base j t ≠ 0 := by rwa [base_eq31]
  letI : Subsingleton ((object T).term (base j t)).M :=
    StalkComplex.nonzero_degree_trivial T (base j t) hbase
  exact tensorZeroFromBase k (fun y : ((object T).term (base j t)).M => Subsingleton.elim y 0) t x

abbrev OrdinaryOmegaHom31 (P : BoundedCoh R) (T : Coh R) (t : ℕ) (q : ℤ) :=
  ∀ i : ℤ, P.cochain.X i →ₗ[R] (omegaComplex k (object T) t).X (i+q)

theorem ordinaryOmegaHom_zero31 (P : BoundedCoh R) (T : Coh R) (t : ℕ) (q : ℤ)
    (h : -(t : ℤ) - q < P.lower) (a : OrdinaryOmegaHom31 k P T t q) : a = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  change a i x = 0
  by_cases hz : (i+q) + (t : ℤ) = 0
  · have hi : i < P.lower := by omega
    letI : Subsingleton (P.cochain.X i) := P.outside i (Or.inl hi)
    rw [Subsingleton.elim x 0, map_zero]
  · exact omegaStalk_off_degree31 k T t (i+q) hz (a i x)

theorem ordinaryOmegaHom_adjacent_zero31 (P : BoundedCoh R) (T : Coh R) (t : ℕ)
    (h : -(t : ℤ) + 1 < P.lower) :
    (∀ a : OrdinaryOmegaHom31 k P T t (-1), a = 0) ∧
      (∀ a : OrdinaryOmegaHom31 k P T t 0, a = 0) :=
  ⟨ordinaryOmegaHom_zero31 k P T t (-1) (by omega),
    ordinaryOmegaHom_zero31 k P T t 0 (by omega)⟩

#print axioms omegaStalk_off_degree31
#print axioms ordinaryOmegaHom_zero31
#print axioms ordinaryOmegaHom_adjacent_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
end
