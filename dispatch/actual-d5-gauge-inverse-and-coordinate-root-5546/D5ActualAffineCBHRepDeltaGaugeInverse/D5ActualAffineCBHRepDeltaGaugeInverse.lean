import D5ActualAffineCBHRepDeltaGaugeConj

/-! Inverses in the literal block-gauge group preserve exactly the
same δ projectors. This avoids silently assuming invertibility of
each block when comparing with the product of vertex groups. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u
private theorem inverse_commutes_same {A : Type u} [Monoid A] (g : Aˣ) (a : A)
    (h : (g : A) * a = a * (g : A)) :
    ((g⁻¹ : Aˣ) : A) * a = a * ((g⁻¹ : Aˣ) : A) := by
  let u : A := g
  let v : A := (g⁻¹ : Aˣ)
  have hu : u * v = 1 := by simp [u, v]
  have hv : v * u = 1 := by simp [u, v]
  calc
    _ = v * (a * (u * v)) := by rw [hu, mul_one]
    _ = v * ((a * u) * v) := by rw [mul_assoc]
    _ = v * ((u * a) * v) := by rw [show a * u = u * a from h.symm]
    _ = (v * u) * (a * v) := by simp only [mul_assoc]
    _ = _ := by rw [hv, one_mul]

variable {S : Type u} [CommRing S]

def blockGaugeInv (g : BlockGauge S) : BlockGauge S :=
  ⟨g.val⁻¹, fun i => inverse_commutes_same g.val (E S i) (g.property i)⟩

theorem blockGaugeInv_offBlock (g : BlockGauge S) (i j : Fin 8)
    (h : rowVertex i ≠ rowVertex j) :
    (((blockGaugeInv g).val : (Mat S)ˣ) : Mat S) i j = 0 :=
  (preserves_projectors_iff_offBlock _).mp (blockGaugeInv g).property i j h

theorem blockGaugeInv_involutive (g : BlockGauge S) : blockGaugeInv (blockGaugeInv g) = g := by
  apply Subtype.ext
  exact inv_inv g.val

#print axioms blockGaugeInv
#print axioms blockGaugeInv_offBlock
#print axioms blockGaugeInv_involutive
end UniversalDelta
