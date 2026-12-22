import HigherReconstruction.HR67OriginalStableSurvivingScalar
import HigherReconstruction.HR67OriginalEndSurvivingCoordinateRadicalRepresentative
import Mathlib.RingTheory.Ideal.Maps

/-! The kernel on the surviving vertex is exactly the image of the
original End radical under the actual Corner.read. No identification
of the Jacobson radical of the quotient is used here. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Λ" => Module.End R (R × M)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)

theorem originalStableSurvivingScalar_ker_eq_read_radical
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) :
    RingHom.ker (AlgHom.toRingHom (originalStableSurvivingScalar D)) =
      Ideal.map (AlgHom.toRingHom q₀) (radical Λ) := by
  let q : Λ →+* A₀ := AlgHom.toRingHom q₀
  let χ : A₀ →+* k := AlgHom.toRingHom (originalStableSurvivingScalar D)
  change RingHom.ker χ = Ideal.map q (radical Λ)
  have hq : Function.Surjective q := ((Standard.C R M).laws k).onto
  have hread (x : Λ) : χ (q x) = D.π x (some ()) :=
    originalStableSurvivingScalar_read D x
  apply Ideal.ext
  intro z
  have himage : z ∈ Ideal.map q (radical Λ) ↔ ∃ x : Λ, x ∈ radical Λ ∧ q x = z :=
    Ideal.mem_map_iff_of_surjective q hq
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := hq z
    have hz' : χ z = 0 := RingHom.mem_ker.mp hz
    have hcoord : D.π x (some ()) = 0 :=
      (hread x).symm.trans ((congrArg χ hx).trans hz')
    let w : Λ := x - (D.π x none) • (Standard.C R M).e
    have hw : w ∈ radical Λ ∧ q w = q x :=
      originalEndSurvivingCoordinate_zero_radicalRepresentative D x hcoord
    exact himage.mpr ⟨w, hw.1, hw.2.trans hx⟩
  · intro hz
    obtain ⟨x, hx, hxz⟩ := himage.mp hz
    have hx' : x ∈ RingHom.ker (AlgHom.toRingHom D.π) := by
      rw [D.kernel]
      exact hx
    have hp : D.π x = 0 := RingHom.mem_ker.mp hx'
    have hcoord : D.π x (some ()) = 0 := congrFun hp (some ())
    exact RingHom.mem_ker.mpr ((congrArg χ hxz).symm.trans ((hread x).trans hcoord))

#print axioms originalStableSurvivingScalar_ker_eq_read_radical
end HigherReconstruction.FiniteQuotient.Recognition
