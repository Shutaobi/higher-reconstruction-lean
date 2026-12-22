import HigherReconstruction.D5GeoCompletedChartTerm
import HigherReconstruction.D5GeoSameCentralActual
import HigherReconstruction.HDModel

/-! The marked map on all eight coordinates: five Cartan parameters,
three surface variables. Reduction does not just agree on the former.
In particular no automorphism of the central surface is being inserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open MvPolynomial (X C)
universe u
variable {K : Type u} [Field K]

abbrev Ambient (K : Type u) [Field K] := MvPolynomial Coord (Cartan K)

def arc (c : K) : Ambient K →+* Surface c :=
  MvPolynomial.eval₂Hom ((algebraMap (Base K) (Surface c)).comp (parameter c))
    (fun j => Ideal.Quotient.mk (equation c) (X j))

theorem arc_C (c : K) (a : Cartan K) :
    arc c (C a) = algebraMap (Base K) (Surface c) (parameter c a) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem arc_X (c : K) (j : Coord) :
    arc c (X j) = Ideal.Quotient.mk (equation c) (X j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem span_arc (c : K) (P : Surface c → Prop)
    (ho : ∀ a : Base K, P (algebraMap (Base K) (Surface c) a))
    (hu : ∀ a : Ambient K, P (arc c a))
    (ha : ∀ d e, P d → P e → P (d + e)) (hm : ∀ d e, P d → P e → P (d * e))
    (d : Surface c) : P d := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective d
  induction p using MvPolynomial.induction_on with
  | C a => exact ho a
  | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
  | mul_X p j hp => rw [map_mul, ←arc_X]; exact hm _ _ hp (hu _)

variable [CharZero K]

def reduce (c : K) : Surface c →+* centralRing K :=
  (overRing c).toRingHom.comp (morphism c)

/-- Constant field elements followed by the literal specialization. -/
def constants (K : Type u) [Field K] : K →+* centralRing K :=
  (Ideal.Quotient.mk _).comp (Fibre.eval0.toRingHom.comp MvPowerSeries.C)

/-- This map is *independent of the disk*. -/
def central (K : Type u) [Field K] : Ambient K →+* centralRing K :=
  MvPolynomial.eval₂Hom
    ((constants K).comp (MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)))
    (fun j => Ideal.Quotient.mk _ (Fibre.eval0 (MvPowerSeries.X (var j))))

theorem vanish_time (c : K) : reduce c (algebraMap (Base K) (Surface c) PowerSeries.X) = 0 := by
  change overRing c (morphism c (Ideal.Quotient.mk _ (C (PowerSeries.X : Base K)))) = 0
  rw [morphism_disk,Section.axis_X]
  exact (ring_kernel (c:=c) (Local.time c)).2 ⟨1,mul_one _⟩

theorem residue_disk (c : K) (a : Base K) :
    reduce c (algebraMap (Base K) (Surface c) a) = constants K (PowerSeries.constantCoeff a) := by
  obtain ⟨b,hb⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (a - PowerSeries.C (PowerSeries.constantCoeff a)) = 0 by simp)
  have hz := congrArg (fun t => reduce c (algebraMap (Base K) (Surface c) t)) hb
  simp only [map_sub, map_mul, vanish_time, zero_mul, sub_eq_zero] at hz
  rw [hz]
  change overRing c (morphism c (Ideal.Quotient.mk _ (C (PowerSeries.C
    (PowerSeries.constantCoeff a))))) = _
  rw [morphism_disk,Section.axis_C]
  rfl

theorem same_central (c : K) : (reduce c).comp (arc c) = central K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,arc_C,residue_disk,central,MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply,←residue_parameter c,RingHom.comp_apply]
  · intro j
    rw [RingHom.comp_apply,arc_X,reduce,RingHom.comp_apply,morphism_mk,embed_X,
      central,MvPolynomial.eval₂Hom_X']
    rfl

#print axioms span_arc
#print axioms vanish_time
#print axioms residue_disk
#print axioms same_central
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
