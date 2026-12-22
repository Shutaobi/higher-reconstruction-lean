import HigherReconstruction.HR67OriginalRawFullPathEndHom
import HigherReconstruction.HR67OriginalEndRadicalSquareProduct

/-! A genuine length-three monomial in the full native alphabet is
evaluated by the same original Raw F in the cube of the actual End
radical. No normal model, potential, or general filtration theorem
for the Raw arrow is added. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open PCDual.GZ.OriginalTensorWords PCDual.GZ.AdicRadical
open scoped Classical

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Aq" => (OriginalFullPathRing k (PCDual.GZ.gamma q))
local notation "Λ" => (Module.End R (R × M))

include D in
theorem originalRawFullPathEndHom_atom_three_mem_radical_cube
    (i : Option Unit) (u v w : Letter (Option Unit) J)
    (h : (PCDual.GZ.gamma q).Composable i [u, v, w]) :
    originalRawFullPathEndHom E F (Literal.atom (k:=k) (q:=Γq) i [u, v, w]) ∈
      (radical Λ)^3 := by
  let f : Aq →ₐ[k] Λ := originalRawFullPathEndHom E F
  have hRad (j : Option Unit) (b : Letter (Option Unit) J) :
      f (Literal.atom (k:=k) (q:=Γq) j [b]) ∈ radical Λ := by
    let y : Aq := Literal.atom (q:=Γq) j [b]
    have hy : y ∈ originalFullPathAugmentationIdeal (k:=k) Γq :=
      (originalFullPathAugmentationIdeal_mem Γq y).mpr
        (originalLengthFloor_atom (k:=k) (q:=Γq) j [b])
    have haug : originalFullPathAugment Γq y = 0 := hy
    change f y ∈ radical Λ
    rw [← D.kernel]
    change D.π (f y) = 0
    exact (originalRawFullPathEndHom_augment E F D y).trans haug
  let x₁ : Aq := Literal.atom (q:=Γq) i [u]
  let x₂ : Aq := Literal.atom (q:=Γq) ((PCDual.GZ.gamma q).dst u) [v]
  let x₃ : Aq := Literal.atom (q:=Γq) ((PCDual.GZ.gamma q).dst v) [w]
  let r : Aq := Literal.atom (q:=Γq) ((PCDual.GZ.gamma q).dst u) [v, w]
  let x : Aq := Literal.atom (q:=Γq) i [u, v, w]
  have hr : x₂ * x₃ = r := by
    change prod x₂ x₃ = r
    exact atom_cons (q:=Γq) ((PCDual.GZ.gamma q).dst u) v [w] h.2
  have hx : (x₁ * x₂) * x₃ = x := by
    rw [mul_assoc, hr]
    change prod x₁ r = x
    exact atom_cons (q:=Γq) i u [v, w] h
  have hval : f x = (f x₁ * f x₂) * f x₃ := by
    rw [← hx, map_mul, map_mul]
  have h₁ : f x₁ ∈ radical Λ := hRad i u
  have h₂ : f x₂ ∈ radical Λ := hRad ((PCDual.GZ.gamma q).dst u) v
  have h₃ : f x₃ ∈ radical Λ := hRad ((PCDual.GZ.gamma q).dst v) w
  have h₁₂ : f x₁ * f x₂ ∈ (radical Λ)^2 := by
    rw [originalEndRadicalSquare_eq_mul R M]
    exact Ideal.mul_mem_mul h₁ h₂
  have hcube : (radical Λ)^3 = (radical Λ)^2 * radical Λ := by
    change (radical Λ)^Nat.succ 2 = _
    rw [Submodule.pow_succ]
  change f x ∈ (radical Λ)^3
  rw [hval, hcube]
  exact Ideal.mul_mem_mul h₁₂ h₃

#print axioms originalRawFullPathEndHom_atom_three_mem_radical_cube
end HigherReconstruction.FiniteQuotient.Recognition
end
