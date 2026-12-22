import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncQuot31

/-! Lower good truncation also applies to the *bounded-above*
finite-term strict K-module that occurs before choosing a finite
representative. Boundedness below is concluded, not taken as an
input. This module does not assert existence of a finite semi-free
replacement or of the whole derived restriction equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalTower BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4300

def nativeKoszulTermCast31 (D : Cochain.{u,u} (P k I)) {i j : ℤ} (e : i=j) :
    D.X i →ₗ[P k I] D.X j :=
  e ▸ LinearMap.id

structure NativeKoszulBoundedAbove31 (F : P k I) where
  D : Cochain.{u,u} (P k I)
  finiteTerm : ∀ i, Module.Finite (P k I) (D.X i)
  upper : ℤ
  beyond : ∀ i, upper < i → Subsingleton (D.X i)
  h : ∀ i, D.X i →ₗ[P k I] D.X (target i (-1))
  square (i : ℤ) (x : D.X i) :
    nativeKoszulTermCast31 D (compDegree i (-1) (-1)) (h (target i (-1)) (h i x)) = 0
  homotopy (i : ℤ) (x : D.X i) :
    nativeKoszulTermCast31 D (postDegree i (-1)) (D.d (target i (-1)) (h i x)) -
      degreeSign (P k I) (-1) •
        nativeKoszulTermCast31 D (preDegree i (-1)) (h (i+1) (D.d i x)) = F • x

namespace NativeKoszulBoundedAbove31
variable (X : NativeKoszulBoundedAbove31 F) (a : ℤ)

def truncBase : BoundedCoh (P k I) :=
  nativeGoodTruncBounded31 X.D a X.upper X.finiteTerm X.beyond

abbrev proj : Chain X.D (X.truncBase a).cochain := nativeGoodTruncProj31 X.D a

def truncH : Homogeneous (X.truncBase a) (X.truncBase a) (-1) :=
  fun i => (nativeGoodTruncIdeal31 X.D a i).mapQ
    (nativeGoodTruncIdeal31 X.D a (target i (-1))) (X.h i)
    (fun _ hx => nativeGoodTruncIdeal_lowerDegree31 X.D a i (X.h i) hx)

theorem truncH_proj (i : ℤ) (x : X.D.X i) :
    X.truncH a i ((X.proj a).app i x) = (X.proj a).app (target i (-1)) (X.h i x) := rfl

private theorem truncD_proj (i : ℤ) (x : X.D.X i) :
    (X.truncBase a).cochain.d i ((X.proj a).app i x) =
      (X.proj a).app (i+1) (X.D.d i x) := rfl

private theorem truncCast_proj {i j : ℤ} (e : i=j) (x : X.D.X i) :
    castComponent (X.truncBase a) e ((X.proj a).app i x) =
      (X.proj a).app j (nativeKoszulTermCast31 X.D e x) := by
  cases e
  rfl

def truncAction : Fibre.KoszulGradedAction31 (X.truncBase a) F where
  h := X.truncH a
  hsq := by
    funext i
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.D a i z
    change compose (X.truncH a) (X.truncH a) i ((X.proj a).app i x) = 0
    rw [compose_eval,truncH_proj,truncH_proj,truncCast_proj,X.square,map_zero]
  dh := by
    funext i
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.D a i z
    change delta (-1) (X.truncH a) i ((X.proj a).app i x) =
      F • ((X.proj a).app (target i ((-1:ℤ)+1)) x)
    have hh := congrArg ((X.proj a).app (target i ((-1:ℤ)+1))) (X.homotopy i x)
    simpa only [delta_eval,truncD_proj,truncH_proj,truncCast_proj,map_sub,map_smul] using hh

def trunc31 : KoszulBounded31 F := ⟨X.truncBase a,X.truncAction a⟩

#print axioms truncBase
#print axioms truncH_proj
#print axioms truncAction
#print axioms trunc31
end NativeKoszulBoundedAbove31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
