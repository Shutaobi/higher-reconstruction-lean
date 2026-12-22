import HigherReconstruction.DiagonalSection31PositiveFittingExponent31
import HigherReconstruction.DiagonalPointHZeroMap

/-! An indecomposable finite H-zero end ring has no element which is
neither invertible nor nilpotent. Apply Fitting to left multiplication,
and evaluate the decomposition of the identity: the two summands are
right ideals, so the image component of 1 is an idempotent. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA.H0

universe u v
variable {k : Type u} [Field k] (D : DiagonalDGA.Algebra.{u,v} k)

private def leftMul31 (x : H0 D) : Module.End k (H0 D) where
  toFun z := x*z
  map_add' a b := mul_add x a b
  map_smul' a y := by
    change x*(a • y) = a • (x*y)
    rw [H0.mul_smul]

private theorem leftMul31_pow_apply (x : H0 D) (n : ℕ) (z : H0 D) :
    ((leftMul31 D x)^n) z = x^n*z := by
  induction n with
  | zero =>
    change z = x^0*z
    rw [pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ' (leftMul31 D x),Module.End.mul_apply,ih,pow_succ' x]
    exact (mul_assoc x (x^n) z).symm

theorem finite_hZero_unit_or_nilpotent31 [Module.Finite k (H0 D)]
    (h : ∀ v : H0 D, v*v=v → v=0 ∨ v=1) (x : H0 D) :
    IsUnit x ∨ IsNilpotent x := by
  obtain ⟨n,hn,hF⟩ := PointRecovery.KS.finite_pow_fitting31 (leftMul31 D x)
  let M : Module.End k (H0 D) := (leftMul31 D x)^n
  let P := LinearMap.ker M
  let Q := LinearMap.range M
  have hPQ : IsCompl P Q := hF
  have heval (z : H0 D) : M z = x^n*z := leftMul31_pow_apply D x n z
  have h₁ : (1 : H0 D) ∈ P ⊔ Q := by
    rw [hPQ.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp h₁
  have hu' : x^n*u=0 := (heval u).symm.trans (LinearMap.mem_ker.mp hu)
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp hv
  have hw' : x^n*w=v := (heval w).symm.trans hw
  have hp : u*v ∈ P := LinearMap.mem_ker.mpr (by rw [heval,← mul_assoc,hu',zero_mul])
  have hq : u*v ∈ Q := by
    refine LinearMap.mem_range.mpr ⟨w-w*v,?_⟩
    rw [heval,mul_sub,← mul_assoc,hw']
    calc
      v-v*v = (1-v)*v := by rw [sub_mul,one_mul]
      _ = u*v := by rw [← huv,add_sub_cancel_right]
  have hzero : u*v=0 := by
    have hz : u*v ∈ P ⊓ Q := ⟨hp,hq⟩
    rw [hPQ.inf_eq_bot] at hz
    simpa using hz
  have hvv : v*v=v := by
    have t := congrArg (fun a : H0 D => a*v) huv
    change (u+v)*v = 1*v at t
    rw [add_mul,one_mul,hzero,zero_add] at t
    exact t
  rcases h v hvv with hv0|hv1
  · right
    refine ⟨n,?_⟩
    have hu1 : u=1 := by simpa only [hv0,add_zero] using huv
    simpa only [hu1,mul_one] using hu'
  · left
    have hsz : n-1+1=n := by omega
    let y : H0 D := x^(n-1)*w
    have hxy : x*y=1 := by
      change x*(x^(n-1)*w)=1
      rw [← mul_assoc,← pow_succ',hsz,hw',hv1]
    have htop : Q=⊤ := by
      apply top_unique
      intro z _
      exact LinearMap.mem_range.mpr ⟨w*z,by rw [heval,← mul_assoc,hw',hv1,one_mul]⟩
    have hbot : P=⊥ := by simpa only [htop,inf_top_eq] using hPQ.inf_eq_bot
    have hyx : y*x=1 := by
      apply sub_eq_zero.mp
      have he : x*(y*x-1)=0 := by
        rw [mul_sub,← mul_assoc,hxy,one_mul,mul_one,sub_self]
      have hz : y*x-1 ∈ P := LinearMap.mem_ker.mpr (by
        rw [heval,← hsz,pow_succ,mul_assoc,he,mul_zero])
      rw [hbot] at hz
      simpa using hz
    exact ⟨⟨x,y,hxy,hyx⟩,rfl⟩

#print axioms finite_hZero_unit_or_nilpotent31
end HigherReconstruction.DiagonalDGA.H0
end
