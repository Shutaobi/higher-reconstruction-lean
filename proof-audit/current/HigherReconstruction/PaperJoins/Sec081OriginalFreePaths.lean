import HigherReconstruction.D5GeoCompletedChartMcKay

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
open Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct

universe u
variable {K Γ : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ]
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2500000

/-- The actual origin of the Cartan, not the c=0 arc. -/
local instance cartanZeroPath22 : Algebra (Cartan K) K :=
  (MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)).toAlgebra

variable (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)

private def middleC22 : Γ := T.X .u₂ * T.X .v₂
private def middleD22 : Γ :=
  (T.X .u₂ * (T.X .plus * T.X .qplus - T.X .minus * T.X .qminus)) * T.X .v₂

/-- Original free-to-free *numerators*: UCDZ, UCZ, UDZ for x,y,z. -/
def freeNumerator22 (j : Coord) : Γ :=
  (T.U * (match j with
    | .x => middleC22 T * middleD22 T
    | .y => middleC22 T
    | .z => middleD22 T)) * T.Z

theorem freeNumerator22_fixed (j : Coord) :
    T.E none * freeNumerator22 T j * T.E none = freeNumerator22 T j := by
  unfold freeNumerator22
  generalize (match j with
    | .x => middleC22 T * middleD22 T
    | .y => middleC22 T
    | .z => middleD22 T) = m
  calc
    T.E none * (T.U * m * T.Z) * T.E none =
        (T.E none * T.U) * m * (T.Z * T.E none) := by simp only [mul_assoc]
    _ = _ := by rw [T.sourceU, T.targetZ]

/-- The central *algebraic* fibre. This corner survives the Cartan-origin
base change; it is deliberately taken before deleting the extending vertex. -/
abbrev originFreeCorner22 : Submodule K (K ⊗[Cartan K] Γ) :=
  Time.fixed (R:=K) ((1 : K) ⊗ₜ[Cartan K] T.E none) ((1 : K) ⊗ₜ[Cartan K] T.E none)

def originFreePath22 (j : Coord) : ↥(originFreeCorner22 T) := by
  refine ⟨(1 : K) ⊗ₜ[Cartan K] freeNumerator22 T j, ?_⟩
  apply (Time.mem_fixed (R:=K) _ _ _).2
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, freeNumerator22_fixed T j]

private def originScale22 (iota : K) : Coord → K
  | .x => (16 * iota)⁻¹
  | .y => (4 : K)⁻¹
  | .z => -(8 : K)⁻¹

def originNormPath22 (iota : K) (j : Coord) : ↥(originFreeCorner22 T) :=
  originScale22 iota j • originFreePath22 T j

/-- Reuse the source paths also in the concrete completed central algebra;
this membership does not assume polynomial generation *after* completion. -/
def completedFreeNumerator22 [Algebra (Ambient K) Γ] (j : Coord) :
    letI := centralAlg K
    ↥(Time.fixed (R:=centralRing K)
      ((1 : centralRing K) ⊗ₜ[Ambient K] T.E none)
      ((1 : centralRing K) ⊗ₜ[Ambient K] T.E none)) := by
  letI := centralAlg K
  refine ⟨(1 : centralRing K) ⊗ₜ[Ambient K] freeNumerator22 T j, ?_⟩
  apply (Time.mem_fixed (R:=centralRing K) _ _ _).2
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, freeNumerator22_fixed T j]

/-- The actual polynomial D5 presentation at b=0, not the full formal
power-series ring treated as a finitely generated algebra. -/
def d5AlgebraicIdeal22 (K : Type u) [Field K] : Ideal (MvPolynomial Coord K) :=
  Ideal.span {MvPolynomial.X Coord.x ^ 2 +
    MvPolynomial.X Coord.y * MvPolynomial.X Coord.z ^ 2 + MvPolynomial.X Coord.y ^ 4}

abbrev d5Algebraic22 (K : Type u) [Field K] := MvPolynomial Coord K ⧸ d5AlgebraicIdeal22 K

/-- `geo` is the actual R→e₀Γ₀e₀ of the structure-sheaf summand.
`read` is the independent representation restricted to this literal corner.
The three observations are on *source paths*, not actions of the original
coordinate scalars. Thus this proves surjectivity, not a pre-fixed scalar gauge. -/
theorem threePathsOnto22 (iota : K)
    {G : Type u} [CommRing G] [Algebra K G]
    (geo : G ≃ₗ[K] ↥(originFreeCorner22 T))
    (read : ↥(originFreeCorner22 T) →ₗ[K] d5Algebraic22 K)
    (theta : G →ₐ[K] d5Algebraic22 K)
    (composite : ∀ g, theta g = read (geo g))
    (observed : ∀ j : Coord, read (originNormPath22 T iota j) =
      Ideal.Quotient.mk (d5AlgebraicIdeal22 K) (MvPolynomial.X j)) :
    Function.Surjective theta := by
  let lift : MvPolynomial Coord K →ₐ[K] G :=
    MvPolynomial.aeval (fun j => geo.symm (originNormPath22 T iota j))
  let quot : MvPolynomial Coord K →ₐ[K] d5Algebraic22 K :=
    Ideal.Quotient.mkₐ K (d5AlgebraicIdeal22 K)
  have same : (theta.comp lift).toRingHom = quot.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change (theta.comp lift) (algebraMap K (MvPolynomial Coord K) k) =
        quot (algebraMap K (MvPolynomial Coord K) k)
      rw [AlgHom.commutes, AlgHom.commutes]
    · intro j
      change theta (lift (MvPolynomial.X j)) = quot (MvPolynomial.X j)
      rw [show lift (MvPolynomial.X j) = geo.symm (originNormPath22 T iota j) by
        simp [lift], composite, geo.apply_symm_apply]
      exact observed j
  intro p
  obtain ⟨f, hf⟩ := (show Function.Surjective quot from Ideal.Quotient.mk_surjective) p
  exact ⟨lift f, (DFunLike.congr_fun same f).trans hf⟩

#print axioms freeNumerator22_fixed
#print axioms originFreePath22
#print axioms completedFreeNumerator22
#print axioms threePathsOnto22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
