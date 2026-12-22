import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! The actual conormal module of one principal ideal, not the ideal
or its square confused with the ambient affine ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {R : Type u} [CommRing R]

abbrev actualWallPrincipalIdeal (r : R) : Ideal R :=
  Ideal.span ({r} : Set R)

def actualWallPrincipalSquare (r : R) : Submodule R (actualWallPrincipalIdeal r) :=
  (((actualWallPrincipalIdeal r)^2 : Ideal R) : Submodule R R).comap
    (actualWallPrincipalIdeal r).subtype

abbrev ActualWallPrincipalConormal (r : R) : Type u :=
  ↥(actualWallPrincipalIdeal r) ⧸ actualWallPrincipalSquare r

def actualWallPrincipalGenerator (r : R) : actualWallPrincipalIdeal r :=
  ⟨r, Ideal.mem_span_singleton_self r⟩


def actualWallPrincipalMul (r : R) : R →ₗ[R] (actualWallPrincipalIdeal r) where
  toFun x := ⟨x*r, (actualWallPrincipalIdeal r).mul_mem_left x (actualWallPrincipalGenerator r).property⟩
  map_add' x y := Subtype.ext (add_mul x y r)
  map_smul' c x := Subtype.ext (mul_assoc c x r)

def actualWallPrincipalMulEquiv (r : R) (hr : IsLeftRegular r) :
    R ≃ₗ[R] (actualWallPrincipalIdeal r) :=
  LinearEquiv.ofBijective (actualWallPrincipalMul r) ⟨by
    intro x y h
    have hh : x*r = y*r := congrArg (fun z : actualWallPrincipalIdeal r => (z:R)) h
    apply hr
    change r*x = r*y
    simpa only [mul_comm r] using hh, by
    intro y
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp y.property
    exact ⟨x, Subtype.ext hx⟩⟩

theorem actualWallPrincipalMulEquiv_maps_ideal (r : R) (hr : IsLeftRegular r) :
    (actualWallPrincipalIdeal r).map (actualWallPrincipalMulEquiv r hr : R →ₗ[R] _) =
      actualWallPrincipalSquare r := by
  ext z
  constructor
  · intro hz
    rcases Submodule.mem_map.mp hz with ⟨x, hx, hz⟩
    have hz' : x*r = (z:R) :=
      congrArg (fun y : actualWallPrincipalIdeal r => (y:R)) hz
    change (z:R) ∈ (actualWallPrincipalIdeal r)^2
    rw [← hz', pow_two]
    exact Ideal.mul_mem_mul hx (actualWallPrincipalGenerator r).property
  · intro hz
    change (z:R) ∈ (actualWallPrincipalIdeal r)^2 at hz
    rw [Ideal.span_singleton_pow] at hz
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hz
    refine Submodule.mem_map.mpr ⟨x*r, Ideal.mem_span_singleton'.mpr ⟨x,rfl⟩, ?_⟩
    apply Subtype.ext
    change (x*r)*r = (z:R)
    simpa only [pow_two, mul_assoc] using hx

def actualWallPrincipalConormalEquiv (r : R) (hr : IsLeftRegular r) :
    (R ⧸ (actualWallPrincipalIdeal r : Submodule R R)) ≃ₗ[R] ActualWallPrincipalConormal r :=
  Submodule.Quotient.equiv _ _ (actualWallPrincipalMulEquiv r hr)
    (actualWallPrincipalMulEquiv_maps_ideal r hr)

theorem actualWallPrincipalConormalEquiv_mk (r : R) (hr : IsLeftRegular r) (x : R) :
    actualWallPrincipalConormalEquiv r hr (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (actualWallPrincipalMul r x) := rfl

#print axioms actualWallPrincipalMulEquiv_maps_ideal
#print axioms actualWallPrincipalConormalEquiv
#print axioms actualWallPrincipalConormalEquiv_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
