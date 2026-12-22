import HigherReconstruction.HHCOSHomBasis

/-! # Suspending the strict dg algebra on its chosen homogeneous basis -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
universe u
variable {k : Type u} [Field k] {X : AlgebraDG k}


structure Augmentation (X : AlgebraDG k) (R : Type u) [Ring R] [Algebra k R] where
  nonpos : X.Nonpositive
  π : X.T →ₐ[k] R
  lower : ∀ {i : ℤ}, i ≠ 0 → ∀ {x}, x ∈ X.W i → π x = 0
  d : ∀ x, π (X.d x) = 0

namespace HomBasis
variable (B : HomBasis X)


def d : Letters k B.I →ₗ[k] Letters k B.I :=
  B.ev.symm.toLinearMap.comp (X.d.comp B.ev.toLinearMap)

def mul : Letters k B.I →ₗ[k] Letters k B.I →ₗ[k] Letters k B.I :=
  LinearMap.mk₂ k (fun x y => B.ev.symm (B.ev x * B.ev y))
    (by intros; simp only [map_add,add_mul])
    (by intros; simp only [map_smul,smul_mul_assoc])
    (by intros; simp only [map_add,mul_add])
    (by intros; simp only [map_smul,mul_smul_comm])

theorem ev_d (x : Letters k B.I) : B.ev (B.d x) = X.d (B.ev x) :=
  B.ev.apply_symm_apply _

theorem ev_mul (x y : Letters k B.I) : B.ev (B.mul x y) = B.ev x * B.ev y :=
  B.ev.apply_symm_apply _

theorem raw_d_grade (i a : B.I) (h : a ∈ (B.d (Finsupp.single i 1)).support) :
    B.g a = B.g i + 1 := by
  have hi : B.ev (Finsupp.single i 1) ∈ X.W (B.g i + 1) := by rw [B.ev_single]; exact B.grade i
  exact add_right_cancel (B.support (X.valid.shift hi) a h)

theorem raw_mul_grade (i j a : B.I)
    (h : a ∈ (B.mul (Finsupp.single i 1) (Finsupp.single j 1)).support) :
    B.g a = B.g i + B.g j + 1 := by
  have h₁ (t : B.I) : B.ev (Finsupp.single t 1) ∈ X.W (B.g t + 1) := by
    rw [B.ev_single]; exact B.grade t
  have e := B.support (X.valid.product (h₁ i) (h₁ j)) a h
  omega

def raw : RawDG k B.g where
  d := B.d
  mul := B.mul
  d_grade := B.raw_d_grade
  mul_grade := B.raw_mul_grade
  sq x := by
    apply B.ev.injective
    rw [ev_d,ev_d,X.valid.square,map_zero]
  assoc x y z := by
    apply B.ev.injective
    simp only [ev_mul,mul_assoc]
  leibniz i y := by
    apply B.ev.injective
    simp only [ev_d,ev_mul,map_add,map_smul,ev_single]
    exact X.valid.leibniz (B.grade i) _

theorem unary (i : B.I) :
    B.ev (B.raw.m [i]) = -X.d (B.ev (Finsupp.single i 1)) := by
  change B.ev (-B.d _) = _
  rw [map_neg,B.ev_d]

theorem binary (i j : B.I) :
    B.ev (B.raw.m [i,j]) = koszulSign k (B.g i) •
      (B.ev (Finsupp.single i 1) * B.ev (Finsupp.single j 1)) := by
  change B.ev (koszulSign k (B.g i) • B.mul _ _) = _
  rw [map_smul,B.ev_mul]

theorem one_ev : B.ev (Finsupp.single B.u₀ 1) = 1 := (B.ev_single _).trans B.unit

theorem sign_unit : koszulSign k (B.g B.u₀) = -1 := by
  rw [B.unitGrade,koszulSign,if_neg (by decide)]

theorem unitUnary : B.raw.m [B.u₀] = 0 := by
  apply B.ev.injective
  rw [unary,B.one_ev,X.d_one,neg_zero,map_zero]

theorem unitLeft (a : B.I) : B.raw.m [B.u₀,a] = -Finsupp.single a 1 := by
  apply B.ev.injective
  rw [binary,sign_unit,B.one_ev,one_mul,neg_smul,one_smul,map_neg]

theorem unitRight (a : B.I) :
    B.raw.m [a,B.u₀] = koszulSign k (B.g a) • Finsupp.single a 1 := by
  apply B.ev.injective
  rw [binary,B.one_ev,mul_one,map_smul]

#print axioms raw
#print axioms unitLeft
#print axioms unitRight
end HomBasis
end HigherReconstruction.HHPrimitive.COS

