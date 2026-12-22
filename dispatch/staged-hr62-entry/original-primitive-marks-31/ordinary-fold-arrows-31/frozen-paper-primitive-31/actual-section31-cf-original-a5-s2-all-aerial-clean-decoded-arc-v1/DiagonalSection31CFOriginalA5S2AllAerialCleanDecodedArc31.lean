import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoidSmooth31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31
import HigherReconstruction.HRMarkedCFRealFaceInnerArcs31

/-! The compact source really uses the existing original inner arc
decoder: both pair coordinates are read in the genuine inner
first-aerial chart, on the same labels and with the original order.
There is no chosen edge correspondence or change of frame. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (hAll : F.aerials = Finset.univ)

include h hAll in
theorem cf31A5AllAerialOriginalInnerArc_mem31 (e : ↥G.arcs) : e.val ∈ F.inner := by
  have hs : e.val.1 ∈ F.aerials := by
    rw [hAll]
    exact Finset.mem_univ _
  have ht : inside F.aerials F.grounds e.val.2 :=
    of_not_not (fun hn => h.2.1 e ⟨hs,hn⟩)
  exact Finset.mem_filter.mpr ⟨e.property,hs,ht⟩

def cf31A5AllAerialOriginalInnerArcDecoded31 (e : ↥G.arcs) :
    Fin (F.aerials.card-1+1) × Vertex (F.aerials.card-1) F.grounds.card :=
  let p := cfDecodeInnerArc31 F (cfActualRealFaceLabels31 F)
    ⟨e.val,cf31A5AllAerialOriginalInnerArc_mem31 F h hAll e⟩
  let a := Fin.cast (Nat.sub_add_cancel ha).symm
  (a p.1, Sum.map a id p.2)

include h hAll in
theorem cf31A5AllAerialOriginalInnerArcDecoded_proper31 (e : ↥G.arcs) :
    (cf31A5AllAerialOriginalInnerArcDecoded31 F h ha hAll e).2 ≠
      .inl (cf31A5AllAerialOriginalInnerArcDecoded31 F h ha hAll e).1 := by
  let r : ↥F.inner := ⟨e.val,cf31A5AllAerialOriginalInnerArc_mem31 F h hAll e⟩
  let p := cfDecodeInnerArc31 F (cfActualRealFaceLabels31 F) r
  let a : Fin F.aerials.card ≃ Fin (F.aerials.card-1+1) :=
    finCongr (Nat.sub_add_cancel ha).symm
  have hp : p.2 ≠ .inl p.1 := cfDecodeInnerArc_proper31 F (cfActualRealFaceLabels31 F) r
  intro eq
  change Sum.map (fun i => a i) id p.2 = .inl (a p.1) at eq
  cases e₂ : p.2 with
  | inl i =>
    rw [e₂] at eq
    have hi : i = p.1 := a.injective (Sum.inl.inj eq)
    exact hp (e₂.trans (congrArg Sum.inl hi))
  | inr j =>
    rw [e₂] at eq
    cases eq

#print axioms cf31A5AllAerialOriginalInnerArc_mem31
#print axioms cf31A5AllAerialOriginalInnerArcDecoded_proper31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
