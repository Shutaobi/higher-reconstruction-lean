import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31

/-! The *actual* lower good truncation ideal of a strict
K(P,F)-module: all degrees below a, boundaries in degree a, zero
above. Both the original differential and the actual degree -1 K
action preserve it. This uses the given action, not an R model in
which h has already been set to zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalTower BoundedCoh
universe u v
variable {R : Type u} [CommRing R]
set_option maxRecDepth 4300

def nativeGoodTruncDInto31 (D : Cochain.{u,v} R) {i j : ℤ} (e : j+1=i) :
    D.X j →ₗ[R] D.X i :=
  e ▸ D.d j

def nativeGoodTruncBoundaries31 (D : Cochain.{u,v} R) (i : ℤ) : Submodule R (D.X i) :=
  LinearMap.range (nativeGoodTruncDInto31 D (j:=i-1) (show i-1+1=i by omega))

theorem nativeGoodTruncDInto_mem31 (D : Cochain.{u,v} R) {i j : ℤ} (e : j+1=i)
    (x : D.X j) : nativeGoodTruncDInto31 D e x ∈ nativeGoodTruncBoundaries31 D i := by
  have h : j = i-1 := by omega
  subst j
  exact ⟨x,rfl⟩

theorem nativeGoodTruncDInto_d31 (D : Cochain.{u,v} R) {i j : ℤ} (e : j+1=i)
    (x : D.X j) : D.d i (nativeGoodTruncDInto31 D e x) = 0 := by
  subst i
  exact D.dd j x

def nativeGoodTruncIdeal31 (D : Cochain.{u,v} R) (a i : ℤ) : Submodule R (D.X i) :=
  if i < a then ⊤ else if i = a then nativeGoodTruncBoundaries31 D i else ⊥

theorem nativeGoodTruncIdeal_d31 (D : Cochain.{u,v} R) (a i : ℤ)
    {x : D.X i} (hx : x ∈ nativeGoodTruncIdeal31 D a i) :
    D.d i x ∈ nativeGoodTruncIdeal31 D a (i+1) := by
  by_cases hl : i+1 < a
  · rw [nativeGoodTruncIdeal31,if_pos hl]
    exact Submodule.mem_top
  by_cases he : i+1 = a
  · rw [nativeGoodTruncIdeal31,if_neg hl,if_pos he]
    exact nativeGoodTruncDInto_mem31 D (i:=i+1) (j:=i) rfl x
  have hnl : ¬i < a := by omega
  by_cases hi : i = a
  · rw [nativeGoodTruncIdeal31,if_neg hnl,if_pos hi] at hx
    rw [nativeGoodTruncIdeal31,if_neg hl,if_neg he]
    obtain ⟨y,hy⟩ := hx
    have hd : D.d i x = 0 := by
      rw [← hy]
      exact nativeGoodTruncDInto_d31 D _ y
    simpa only [hd] using (Submodule.zero_mem (⊥ : Submodule R (D.X (i+1))))
  · rw [nativeGoodTruncIdeal31,if_neg hnl,if_neg hi,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

theorem nativeGoodTruncIdeal_lowerDegree31 (D : Cochain.{u,v} R) (a i : ℤ)
    (h : D.X i →ₗ[R] D.X (target i (-1)))
    {x : D.X i} (hx : x ∈ nativeGoodTruncIdeal31 D a i) :
    h x ∈ nativeGoodTruncIdeal31 D a (target i (-1)) := by
  by_cases hi : i ≤ a
  · have ht : target i (-1) < a := by
      change i + (-1) < a
      omega
    rw [nativeGoodTruncIdeal31,if_pos ht]
    exact Submodule.mem_top
  · have hl : ¬i < a := by omega
    have he : i ≠ a := by omega
    rw [nativeGoodTruncIdeal31,if_neg hl,if_neg he,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

variable {k I : Type u} [Field k] {F : P k I}
theorem actualKoszulGoodTruncIdeal_h31 (X : KoszulBounded31 F) (a i : ℤ)
    {x : X.base.cochain.X i} (hx : x ∈ nativeGoodTruncIdeal31 X.base.cochain a i) :
    X.action.h i x ∈ nativeGoodTruncIdeal31 X.base.cochain a (target i (-1)) :=
  nativeGoodTruncIdeal_lowerDegree31 X.base.cochain a i (X.action.h i) hx

#print axioms nativeGoodTruncDInto_mem31
#print axioms nativeGoodTruncDInto_d31
#print axioms nativeGoodTruncIdeal_d31
#print axioms actualKoszulGoodTruncIdeal_h31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
