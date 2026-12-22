import HigherReconstruction.D5GeoCompletedChartCoordinates

/-! Reduction on the actual coordinate-action data. On an original chart
it suffices to inspect X,Y,Z; all power series in t, Cartan coefficients,
and higher polynomials are then forced. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open MvPolynomial (X C)
open scoped TensorProduct
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
variable {K : Type u} [Field K]

def centralAlg (K : Type u) [Field K] : Algebra (Ambient K) (centralRing K) :=
  (central K).toAlgebra

variable [CharZero K]
def surfaceAlg (c : K) : Algebra (Surface c) (centralRing K) := (reduce c).toAlgebra
def timeAlg (c : K) : Algebra (Local.BaseRing c) (centralRing K) := (timeMap c).q.toAlgebra
def completeAlg (c : K) : Algebra (Ambient K) (Local.BaseRing c) :=
  ((morphism c).comp (arc c)).toAlgebra

attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

theorem time_tower (c : K) : IsScalarTower (Surface c) (Local.BaseRing c) (centralRing K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

variable [Algebra (Cartan K) (Base K)] (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)

def completedSquare (mark : algebraMap (Cartan K) (Base K) = parameter c) :
    Square (Cartan K) (Base K) (Ambient K) (Surface c) (Local.BaseRing c) where
  σ := arc c
  coeff a := by rw [mark]; exact arc_C c a
  fixed _ := rfl
  generated := span_arc c

def centralSquare (mark : algebraMap (Cartan K) (Base K) = parameter c) :
    Square (Cartan K) (Base K) (Ambient K) (Surface c) (centralRing K) where
  σ := arc c
  coeff a := by rw [mark]; exact arc_C c a
  fixed u := (congrArg (fun f : Ambient K →+* centralRing K => f u) (same_central c)).symm
  generated := span_arc c

variable {N : Type u} [AddCommGroup N] [Module (Cartan K) N] [Module (Ambient K) N]
  [IsScalarTower (Cartan K) (Ambient K) N]
  [Module (Surface c) (Base K ⊗[Cartan K] N)]
  [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] N)]

def OnCoordinates (N : Type u) [AddCommGroup N] [Module (Cartan K) N] [Module (Ambient K) N]
    [Module (Surface c) (Base K ⊗[Cartan K] N)] : Prop :=
  ∀ j : Coord, ∀ n : N, (Ideal.Quotient.mk (equation c) (X j)) •
    ((1 : Base K) ⊗ₜ[Cartan K] n) = (1 : Base K) ⊗ₜ[Cartan K] ((X j : Ambient K) • n)

theorem on_original (h : OnCoordinates c N) : Original (centralSquare c mark) N := by
  intro p
  change ∀ n : N, arc c p • ((1 : Base K) ⊗ₜ[Cartan K] n) =
    (1 : Base K) ⊗ₜ[Cartan K] (p • n)
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro n
    rw [arc_C,← mark,IsScalarTower.algebraMap_smul (Surface c),
      show (C a : Ambient K) = algebraMap (Cartan K) (Ambient K) a from rfl,
      IsScalarTower.algebraMap_smul (Ambient K),one_tmul_scale]
  | add p q hp hq =>
    intro n
    rw [map_add,add_smul,add_smul,TensorProduct.tmul_add,hp,hq]
  | mul_X p j hp =>
    intro n
    rw [map_mul,mul_smul,mul_smul,arc_X,h j n,hp]

def compare (h : OnCoordinates c N) :
    centralRing K ⊗[Surface c] (Base K ⊗[Cartan K] N) ≃ₗ[centralRing K]
      centralRing K ⊗[Ambient K] N :=
  term (centralSquare c mark) (on_original c mark h)

def compareComplete (h : OnCoordinates c N) :
    Local.BaseRing c ⊗[Surface c] (Base K ⊗[Cartan K] N) ≃ₗ[Local.BaseRing c]
      Local.BaseRing c ⊗[Ambient K] N :=
  term (completedSquare c mark) (on_original c mark h)

#print axioms time_tower
#print axioms on_original
#print axioms compare
#print axioms compareComplete
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
