import HigherReconstruction.D5GeoFoldAR

/-! The O-dual of the entire even algebra, not just its torsion-free
quotient. Multiplication on each side is tracked, with the two arguments
contravariantly interchanged by the linear dual. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

open ResidueDual ResidueDual.Series
namespace Dual
variable [Algebra (O K) R]

def quotient (K R : Type u) [Field K] [Ring R] [Algebra (O K) R] :
    R →ₐ[O K] Red K R := Ideal.Quotient.mkₐ _ _

def pre : (Red K R →ₗ[O K] O K) →ₗ[O K] (R →ₗ[O K] O K) where
  toFun f := f.comp (quotient K R).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Algebra K R] in
theorem pre_bijective : Function.Bijective (pre (K:=K) (R:=R)) := by
  constructor
  · intro f g eq
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective (O K) (torsion K R) z
    exact DFunLike.congr_fun eq a
  · intro f
    have h : (torsion K R).restrictScalars (O K) ≤ LinearMap.ker f := by
      rintro a ⟨n,hn⟩
      have e := congrArg f hn
      rw [map_smul,map_zero,smul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero n PowerSeries.X_ne_zero)
    exact ⟨((torsion K R).restrictScalars (O K)).liftQ f h,rfl⟩

def preEquiv : (Red K R →ₗ[O K] O K) ≃ₗ[O K] (R →ₗ[O K] O K) :=
  LinearEquiv.ofBijective pre pre_bijective

variable [IsScalarTower K (O K) R] [Module.Finite K (R ⧸ atX K R)]
    (p : Dual X) (s : Separated K R)

def reduced : X.B ≃ₗ[K] Omega K (Red K R) :=
  (p.pair.trans ((reduce s).arrowCongr (LinearEquiv.refl K K))).trans Omega.unwrap.symm

theorem reduced_apply (b : X.B) (z : Principal K R) :
    Omega.unwrap (p.reduced s b) (reduce s z) = p.pair b z := by
  change p.pair b ((reduce s).symm (reduce s z)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem reduced_left (a : R) (b : X.B) :
    p.reduced s (X.L a b) = Omega.left ((build s).q a) (p.reduced s b) := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (reduce s).surjective z
  change _ = Omega.unwrap (p.reduced s b)
    (onPrincipal (LinearMap.mulRight (O K) ((build s).q a)) (reduce s w))
  rw [reduced_apply,← reduce_right,reduced_apply,p.left]

theorem reduced_right (a : R) (b : X.B) :
    p.reduced s (X.D a b) = Omega.right ((build s).q a) (p.reduced s b) := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (reduce s).surjective z
  change _ = Omega.unwrap (p.reduced s b)
    (onPrincipal (LinearMap.mulLeft (O K) ((build s).q a)) (reduce s w))
  rw [reduced_apply,← reduce_left,reduced_apply,p.right]

open Classical in
def frame : X.B ≃ₗ[K] (R →ₗ[O K] O K) :=
  ((p.reduced s).trans (Omega.dual (build s).basis)).trans (preEquiv.restrictScalars K)

open Classical in
theorem frame_apply (b : X.B) (x : R) :
    p.frame s b x = Omega.dual (build s).basis (p.reduced s b) ((build s).q x) := rfl

theorem frame_left (a : R) (b : X.B) (x : R) :
    p.frame s (X.L a b) x = p.frame s b (x*a) := by
  classical
  rw [frame_apply,frame_apply,reduced_left,Omega.dual_left,map_mul (build s).q]

theorem frame_right (a : R) (b : X.B) (x : R) :
    p.frame s (X.D a b) x = p.frame s b (a*x) := by
  classical
  rw [frame_apply,frame_apply,reduced_right,Omega.dual_right,map_mul (build s).q]

theorem frame_scalar (r : O K) (b : X.B) :
    p.frame s (X.L (algebraMap (O K) R r) b) = r • p.frame s b := by
  apply LinearMap.ext
  intro x
  rw [frame_left,← Algebra.commutes,← Algebra.smul_def,map_smul]
  rfl

end Dual

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
