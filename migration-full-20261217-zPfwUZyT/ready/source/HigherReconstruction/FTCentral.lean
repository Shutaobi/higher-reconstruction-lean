import HigherReconstruction.FTScalar

/-!
# The affine maximal ideal acts by positive order on any nonzero closed fibre
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] {c : K}


variable {B S : Type u} [Ring B] [CommRing S] [Algebra S B] [Algebra (Base K) B]
    {D : Diagram (Weyl.diskArc c) B} {L : Ideal S}
    (p : Presented D)
    (ti : scalar (ideal K) B ≤ scalar L B)
    (proper : (1:B) ∉ scalar L B)
include ti proper

theorem center_high {z : B} (hz : z ∈ scalar L B)
    (comm : ∀ a, Commute z (D.X a)) :
    p.toSeries (ideal K) z ∈ cut (ideal K) (Weyl.diskArc c) 1 := by
  have h (a : Edge) : Commute (p.toSeries (ideal K) z)
      (arr (ideal K) (Weyl.diskArc c) a) := by
    rw [←p.toSeries_a]
    exact (comm a).map _
  rcases central_split _ h with good | ⟨u,hu⟩
  · exact good
  have q := power_scalar hu
  rw [←map_smul,← map_one (p.toSeries (ideal K)),←map_sub,←map_pow] at q
  have r := p.reflects (low_arc c) 1 ((1-u • z)^13)
  rw [pow_one] at r
  have t := ti (r.mp q)
  have hu' : u • z ∈ scalar L B := by
    rw [Algebra.smul_def]
    exact (scalar _ _).mul_mem_left _ hz
  rw [←reduce_zero,map_pow,map_sub,map_one,(reduce_zero _).mpr hu',sub_zero,one_pow] at t
  exact absurd ((reduce_zero (I:=L) (1:B)).mp (by rw [map_one];exact t)) proper

theorem image_high {s : S} (hs : s ∈ L) :
    p.toSeries (ideal K) (algebraMap S B s) ∈ cut (ideal K) (Weyl.diskArc c) 1 :=
  center_high p ti proper (by rw [Algebra.algebraMap_eq_smul_one];exact scalar_smul hs _)
    (fun _ => Algebra.commutes _ _)

#print axioms center_high
#print axioms image_high
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

