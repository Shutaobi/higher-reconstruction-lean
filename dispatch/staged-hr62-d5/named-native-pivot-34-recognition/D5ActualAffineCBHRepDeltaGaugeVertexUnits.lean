import D5ActualAffineCBHRepDeltaGaugeInverse
import D5ActualAffineCBHRepDeltaVertexBlockRestrict

/-! A literal δ block gauge is exactly a family of invertible matrices
on the six original vertex blocks; the inverse is the same block assembly. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)

universe u
variable {S : Type u} [CommRing S]

abbrev DeltaVertexUnits (S : Type u) [CommRing S] :=
  (v : Option V) → (Matrix (DeltaVertexRows v) (DeltaVertexRows v) S)ˣ

def blockGaugeToVertexUnits (g : BlockGauge S) : DeltaVertexUnits S := by
  let M : Mat S := g.val
  let N : Mat S := (g.val⁻¹ : (Mat S)ˣ)
  have hM : ∀ i j : Fin 8, rowVertex i ≠ rowVertex j → M i j = 0 :=
    (preserves_projectors_iff_offBlock M).mp g.property
  have hN : ∀ i j : Fin 8, rowVertex i ≠ rowVertex j → N i j = 0 :=
    blockGaugeInv_offBlock g
  have hMN : M * N = 1 := by simp [M, N]
  have hNM : N * M = 1 := by simp [M, N]
  intro v
  refine ⟨deltaRestrictBlocks S M v, deltaRestrictBlocks S N v, ?_, ?_⟩
  · exact (congrFun (deltaRestrict_mul S M N hM hN).symm v).trans
      ((congrArg (fun P => deltaRestrictBlocks S P v) hMN).trans (congrFun (deltaRestrict_one S) v))
  · exact (congrFun (deltaRestrict_mul S N M hN hM).symm v).trans
      ((congrArg (fun P => deltaRestrictBlocks S P v) hNM).trans (congrFun (deltaRestrict_one S) v))

def vertexUnitsToBlockGauge (g : DeltaVertexUnits S) : BlockGauge S := by
  let m : DeltaVertexMatrices S := fun v => (g v).val
  let n : DeltaVertexMatrices S := fun v => (g v).inv
  have hm : m * n = 1 := funext fun v => (g v).val_inv
  have hn : n * m = 1 := funext fun v => (g v).inv_val
  let f := deltaAssembleBlocks S
  let h : (Mat S)ˣ := ⟨f m, f n,
    ((f.map_mul m n).symm.trans (congrArg f hm)).trans f.map_one,
    ((f.map_mul n m).symm.trans (congrArg f hn)).trans f.map_one⟩
  exact ⟨h, (preserves_projectors_iff_offBlock _).mpr (deltaAssembleBlocks_different S m)⟩

def blockGaugeEquivVertexUnits : BlockGauge S ≃ DeltaVertexUnits S where
  toFun := blockGaugeToVertexUnits
  invFun := vertexUnitsToBlockGauge
  left_inv g := Subtype.ext (Units.ext (deltaAssembleRestrict S _
    ((preserves_projectors_iff_offBlock _).mp g.property)))
  right_inv g := funext (fun v => Units.ext (congrFun (deltaRestrictAssemble S (fun u => (g u).val)) v))

#print axioms blockGaugeToVertexUnits
#print axioms vertexUnitsToBlockGauge
#print axioms blockGaugeEquivVertexUnits
end UniversalDelta
