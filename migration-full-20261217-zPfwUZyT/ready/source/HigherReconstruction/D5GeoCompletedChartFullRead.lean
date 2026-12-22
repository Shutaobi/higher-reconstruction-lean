import HigherReconstruction.D5GeoCompletedChartMarkedTerm
import HigherReconstruction.D5GeoCompletedChartCorners
import HigherReconstruction.D5GeoCompletedChartFamilies

/-! On the actual completed chart (before cutting by t), the
composition of the two changes of scalars is multiplicative, with
the original generator fixed, and respects the original maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ Δ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    [Ring Δ] [Algebra (Cartan K) Δ] [Algebra (Ambient K) Δ]
    [IsScalarTower (Cartan K) (Ambient K) Δ]
    (h : OnFamily (K:=K) Γ) (h' : OnFamily (K:=K) Δ)
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "U" => Ambient K

def fullRead (h : OnFamily (K:=K) Γ) :
    letI := familyAlgebra c mark h
    R ⊗[D] (O ⊗[B] Γ) ≃ₐ[R] R ⊗[U] Γ := by
  letI := familyAlgebra c mark h
  letI := familyTower c mark h
  exact markedTerm (Γ:=Γ) (completedSquare c mark) (on_original c mark (familyCoordinates c mark h))

#print axioms fullRead

theorem fullRead_original (x : Γ) :
    letI := familyAlgebra c mark h
    fullRead c mark h (originalSection c (Γ:=Γ) x) = (1:R) ⊗ₜ[U] x := by
  letI := familyAlgebra c mark h
  letI := familyTower c mark h
  exact markedTerm_original (Γ:=Γ) (completedSquare c mark) (on_original c mark (familyCoordinates c mark h)) x

theorem fullRead_natural (f : Γ →ₗ[Ambient K] Δ) :
    letI := familyAlgebra c mark h
    letI := familyAlgebra c mark h'
    ∀ x : R ⊗[D] (O ⊗[B] Γ),
      fullRead c mark h' ((familyRestriction c mark h h' f).baseChange R x) =
        f.baseChange R (fullRead c mark h x) := by
  letI := familyAlgebra c mark h
  letI := familyTower c mark h
  letI := familyAlgebra c mark h'
  letI := familyTower c mark h'
  intro x
  exact markedTerm_natural (Γ:=Γ) (Δ:=Δ) (completedSquare c mark)
    (on_original c mark (familyCoordinates c mark h))
    (on_original c mark (familyCoordinates c mark h'))
    f (familyRestriction c mark h h' f) (fun _ => rfl) x

#print axioms fullRead_original
#print axioms fullRead_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift

