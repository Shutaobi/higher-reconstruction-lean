import D5ActualAffineCBHTraceRepGaugeInvariant
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! The literal block-gauge invariant subalgebra, defined by the
functor-of-points condition in the base universe. The extending corner
entry factors into it; no surjectivity or injectivity is asserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable {R : Type u} [CommRing R] (lam : Option V → R)

def gaugeInvariantSubalgebra : Subalgebra R (CoordinateRing lam) where
  carrier := {z | ∀ (S : Type u) [CommRing S] [Algebra R S] (x : TestPoint lam S) (g : BlockGauge S),
    pointRead (gaugePoint x g) z = pointRead x z}
  zero_mem' := by
    intro S instS algS x g
    simp only [map_zero]
  one_mem' := by
    intro S instS algS x g
    simp only [map_one]
  add_mem' := by
    intro a b ha hb S instS algS x g
    simp only [map_add, ha S x g, hb S x g]
  mul_mem' := by
    intro a b ha hb S instS algS x g
    simp only [map_mul, ha S x g, hb S x g]
  algebraMap_mem' r := by
    intro S instS algS x g
    simp only [AlgHom.commutes]

variable (K : Type u) [Field K] [CharZero K]

theorem traceRepCornerEntry_mem_gaugeInvariant (a : TraceExtendingCorner K) :
    traceRepCornerEntry K a ∈ gaugeInvariantSubalgebra (traceParam K) := by
  intro S instS algS x g
  exact traceRepCornerEntry_testGauge K x g a

def traceRepCornerInvariant :
    TraceExtendingCorner K →ₐ[ActualCBHAffineTraceBase K] gaugeInvariantSubalgebra (traceParam K) :=
  (traceRepCornerEntry K).codRestrict (gaugeInvariantSubalgebra (traceParam K)) (traceRepCornerEntry_mem_gaugeInvariant K)

theorem traceRepCornerInvariant_val (a : TraceExtendingCorner K) :
    (traceRepCornerInvariant K a).val = traceRepCornerEntry K a :=
  rfl

#print axioms gaugeInvariantSubalgebra
#print axioms traceRepCornerEntry_mem_gaugeInvariant
#print axioms traceRepCornerInvariant_val
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
