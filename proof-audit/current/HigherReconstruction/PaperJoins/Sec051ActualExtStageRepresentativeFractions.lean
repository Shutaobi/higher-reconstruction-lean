import HigherReconstruction.PaperJoins.Sec051NativeLocOrdinaryReduction
import Mathlib.RingTheory.Ideal.Operations

/-! Stage representatives for Ext¹(Z/Jⁿ,N) and their values in the actual
geometric cokernel. This file does not redefine Ext, its colimit, or H¹_J. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc.ExtStage
universe u
variable {R Z N N' : Type u} [CommRing R] [CommRing Z] [Algebra R Z]
    [AddCommGroup N] [Module R N] [Module Z N]
    [AddCommGroup N'] [Module R N'] [Module Z N']
    (t : R) (J : Ideal Z) (ht : algebraMap R Z t ∈ J)

/-- u represents the pushout of 0→Jⁿ→Z→Z/Jⁿ→0, with its positive connecting
sign. The denominator lies in R; the ideal and u are over Z. -/
def extStageLayer51 (n : ℕ) (u : ↥(J^n) →ₗ[Z] N) : H t N :=
  layer t N n (u ⟨(algebraMap R Z t)^n,Ideal.pow_mem_pow ht n⟩)

private theorem layerShift51 (n j : ℕ) (x : N) :
    layer t N (n+j) (t^j • x) = layer t N n x := by
  have d : den t (n+j) = den t n * den t j := Subtype.ext (pow_add t n j)
  change project t N (LocalizedModule.mk (t^j • x) (den t (n+j))) =
    project t N (LocalizedModule.mk x (den t n))
  rw [d]
  exact congrArg (project t N) (LocalizedModule.mk_cancel_common_right (den t n) (den t j) x)

variable [IsScalarTower R Z N]

theorem extStage_restrictionZero51 (n : ℕ) (v : Z →ₗ[Z] N) :
    extStageLayer51 t J ht n (v.comp (J^n).subtype) = 0 := by
  have val : v ((algebraMap R Z t)^n) = t^n • v 1 := by
    calc
      _ = v (((algebraMap R Z t)^n) • (1 : Z)) := by rw [smul_eq_mul,mul_one]
      _ = (algebraMap R Z t)^n • v 1 := v.map_smul _ _
      _ = _ := by rw [← map_pow (algebraMap R Z) t n,IsScalarTower.algebraMap_smul]
  change layer t N n (v ((algebraMap R Z t)^n)) = 0
  rw [val]
  exact (congrArg (project t N) (LocalizedModule.mk_cancel (den t n) (v 1))).trans
    (enter_zero t N (v 1))

theorem extStage_next51 (n : ℕ) (u : ↥(J^n) →ₗ[Z] N) :
    extStageLayer51 t J ht (n+1)
      (u.comp (Submodule.inclusion (Ideal.pow_le_pow_right (I:=J) (Nat.le_succ n)))) =
      extStageLayer51 t J ht n u := by
  let x : ↥(J^n) := ⟨(algebraMap R Z t)^n,Ideal.pow_mem_pow ht n⟩
  let y : ↥(J^(n+1)) := ⟨(algebraMap R Z t)^(n+1),Ideal.pow_mem_pow ht (n+1)⟩
  let i : ↥(J^(n+1)) →ₗ[Z] ↥(J^n) :=
    Submodule.inclusion (Ideal.pow_le_pow_right (I:=J) (Nat.le_succ n))
  have hi : i y = (algebraMap R Z t) • x := by
    apply Subtype.ext
    exact pow_succ' (algebraMap R Z t) n
  change layer t N (n+1) (u (i y)) = layer t N n (u x)
  rw [hi,u.map_smul,IsScalarTower.algebraMap_smul]
  simpa only [pow_one] using layerShift51 t n 1 (u x)

theorem extStage_map51 [IsScalarTower R Z N'] (n : ℕ) (u : ↥(J^n) →ₗ[Z] N)
    (v : N →ₗ[Z] N') :
    OriginalReductionPC.mapH t (v.restrictScalars R) (extStageLayer51 t J ht n u) =
      extStageLayer51 t J ht n (v.comp u) :=
  OriginalReductionPC.mapH_layer t (v.restrictScalars R) n _

/-- Apply to the *same transported* u on the target centre, with a=θ(g).
This proves the denominator-change square at each Yoneda representative. -/
theorem extStage_changeDenominator51 (a c : Z) (ha : a ∈ J) (r n : ℕ)
    (h : (algebraMap R Z t)^(r+1) = a*c) (u : ↥(J^n) →ₗ[Z] N) :
    extStageLayer51 t J ht n u =
      layer t N ((r+1)*n) (c^n • u ⟨a^n,Ideal.pow_mem_pow ha n⟩) := by
  let x : ↥(J^n) := ⟨(algebraMap R Z t)^n,Ideal.pow_mem_pow ht n⟩
  let y : ↥(J^n) := ⟨a^n,Ideal.pow_mem_pow ha n⟩
  have eq : (algebraMap R Z t)^(r*n) • x = c^n • y := by
    apply Subtype.ext
    change (algebraMap R Z t)^(r*n) * (algebraMap R Z t)^n = c^n * a^n
    calc
      _ = (algebraMap R Z t)^((r+1)*n) := by rw [Nat.add_mul,Nat.one_mul,pow_add]
      _ = ((algebraMap R Z t)^(r+1))^n := pow_mul _ _ _
      _ = _ := by rw [h,mul_pow,mul_comm (a^n) (c^n)]
  have num := (u.map_smul ((algebraMap R Z t)^(r*n)) x).symm.trans
    ((congrArg u eq).trans (u.map_smul (c^n) y))
  rw [← map_pow (algebraMap R Z) t (r*n),IsScalarTower.algebraMap_smul] at num
  have hn : (r+1)*n = n+r*n := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  change layer t N n (u x) = layer t N ((r+1)*n) (c^n • u y)
  rw [hn]
  exact (layerShift51 t n (r*n) (u x)).symm.trans (congrArg (layer t N (n+r*n)) num)

#print axioms extStage_restrictionZero51
#print axioms extStage_next51
#print axioms extStage_map51
#print axioms extStage_changeDenominator51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc.ExtStage
end
