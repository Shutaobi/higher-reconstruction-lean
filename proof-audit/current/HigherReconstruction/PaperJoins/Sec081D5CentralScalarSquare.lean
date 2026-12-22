import HigherReconstruction.D5GeoCompletedChartCoordinates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.CentralBinary22
open GenericDoubleRoot Singular Chart Moment Moment.Transfer
open Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction

universe u
variable {K : Type u} [Field K]
set_option maxHeartbeats 1800000

/-- No independent surface, completion or unspecified isomorphism. Axis.u is paper Y. -/
abbrev Presented22 (K : Type u) [Field K] :=
  (MvPowerSeries Chart.Axis K) ⧸ Ideal.span
    { (MvPowerSeries.X (.x : Chart.Axis) : MvPowerSeries Chart.Axis K)^2 +
      MvPowerSeries.X (.u : Chart.Axis)*(MvPowerSeries.X (.z : Chart.Axis))^2 +
      (MvPowerSeries.X (.u : Chart.Axis))^4 }

def literalPresentation22 (K : Type u) [Field K] : centralRing K ≃+* Presented22 K :=
  RingEquiv.refl _

def originalAxis22 : Coord → Chart.Axis
  | .x => .x | .y => .u | .z => .z

theorem nativeSpatial22 (K : Type u) [Field K] (j : Coord) :
    central K (MvPolynomial.X j) = Ideal.Quotient.mk _ (MvPowerSeries.X (originalAxis22 j)) := by
  rw [central,MvPolynomial.eval₂Hom_X']
  cases j <;> rw [Fibre.eval0,Surface.cut_X,var,Surface.hyper,originalAxis22]

theorem nativeCoefficient22 (p : Cartan K) :
    central K (MvPolynomial.C p) = Ideal.Quotient.mk _
      (MvPowerSeries.C ((MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)) p)) := by
  rw [central,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
  change Ideal.Quotient.mk _ (Fibre.eval0 (MvPowerSeries.C _)) = _
  exact congrArg (Ideal.Quotient.mk _) ((Fibre.eval0 (K:=K)).commutes _)

abbrev Plane22 (K : Type u) := MvPowerSeries (Fin 2) K

/-- Images of precisely the native axes in the completion of the same binary plane. -/
def values22 (ii : K) (j : Chart.Axis) : Plane22 K :=
  let u : Plane22 K := MvPowerSeries.X 0
  let v : Plane22 K := MvPowerSeries.X 1
  let t : Plane22 K := MvPowerSeries.C ((2 : K)⁻¹)
  match j with
  | .x => t*((u*v)*(u^6-v^6))
  | .u => (u*v)^2
  | .z => (MvPowerSeries.C ii*t)*(u^6+v^6)

private theorem admissible22 (ii : K) : MvPowerSeries.HasSubst (values22 ii) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  cases j <;> simp [values22]

private def sub22 (ii : K) : Ring3 K →ₐ[K] Plane22 K :=
  MvPowerSeries.substAlgHom (admissible22 ii)

private theorem subX22 (ii : K) (j : Chart.Axis) : sub22 ii (MvPowerSeries.X j) = values22 ii j :=
  MvPowerSeries.substAlgHom_X (admissible22 ii) j

private theorem killsNativeSurf22 [CharZero K] (ii : K) (hii : ii^2 = -1) :
    sub22 ii (Surface.surf : Ring3 K) = 0 := by
  let u : Plane22 K := MvPowerSeries.X 0
  let v : Plane22 K := MvPowerSeries.X 1
  let t : Plane22 K := MvPowerSeries.C ((2:K)⁻¹)
  let i : Plane22 K := MvPowerSeries.C ii
  have ti : (2:Plane22 K)*t = 1 := by
    have e : (2:K)*(2:K)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    let C₀ : K →+* Plane22 K := MvPowerSeries.C
    have two : C₀ (2:K) = (2:Plane22 K) := map_ofNat C₀ 2
    calc
      (2:Plane22 K)*t = C₀ (2:K)*C₀ ((2:K)⁻¹) :=
        congrArg (fun z : Plane22 K => z*t) two.symm
      _ = C₀ ((2:K)*(2:K)⁻¹) := (C₀.map_mul _ _).symm
      _ = C₀ 1 := congrArg (fun z : K => C₀ z) e
      _ = 1 := C₀.map_one
  have sq : i^2 = -1 := by
    simpa [i] using congrArg (MvPowerSeries.C : K →+* Plane22 K) hii
  simp only [Surface.surf,map_add,map_mul,map_pow,subX22]
  change (t*((u*v)*(u^6-v^6)))^2 +
    (u*v)^2 * ((i*t)*(u^6+v^6))^2 + ((u*v)^2)^4 = 0
  calc _ = (u*v)^2*(t^2*((u^6-v^6)^2+i^2*(u^6+v^6)^2))+(u*v)^8 := by ring
       _ = (u*v)^8*(1-(2*t)^2) := by rw [sq]; ring
       _ = 0 := by rw [ti]; ring

/-- The original completed surface acts on the binary plane by a genuine power-series
    substitution. This is not a claim about the geometric κ on a preassigned Γ. -/
def nativeBinaryRead22 [CharZero K] (ii : K) (hii : ii^2 = -1) : centralRing K →+* Plane22 K :=
  Ideal.Quotient.lift _ (sub22 ii).toRingHom (by
    intro z hz
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp hz
    change sub22 ii (b*(Surface.surf : Ring3 K)) = 0
    rw [map_mul,killsNativeSurf22 ii hii,mul_zero])

/-- One native square reads every ambient polynomial, not just the names of X,Y,Z.
    In particular every original Cartan parameter vanishes and all K scalars are retained. -/
theorem nativeSquare22 [CharZero K] (ii : K) (hii : ii^2 = -1) :
    (nativeBinaryRead22 ii hii).comp (central K) =
    MvPolynomial.eval₂Hom
      (MvPowerSeries.C.comp (MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)))
      (values22 ii ∘ originalAxis22) := by
  apply MvPolynomial.ringHom_ext
  · intro p
    rw [RingHom.comp_apply,nativeCoefficient22,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
    exact (sub22 ii).commutes _
  · intro j
    rw [RingHom.comp_apply,nativeSpatial22,MvPolynomial.eval₂Hom_X']
    exact subX22 ii _

#print axioms literalPresentation22
#print axioms nativeSpatial22
#print axioms nativeSquare22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.CentralBinary22
end
