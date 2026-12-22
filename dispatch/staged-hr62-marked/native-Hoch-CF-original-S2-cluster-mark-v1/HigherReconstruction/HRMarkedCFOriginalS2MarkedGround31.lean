import HigherReconstruction.HRMarkedCFOriginalS2ActualLeibnizIndex31

/-! Precisely the new real label on the actual quotient graph has no
outer target in the parent. All other outer labels are literal parents,
and the fresh label is at the original before position. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

def cfOriginalS2MarkedGround31 : Fin (m-F.grounds.card+1) := L.og.symm none

theorem cfOriginalS2MarkedGround_read31 : L.og (cfOriginalS2MarkedGround31 F L) = none :=
  L.og.apply_symm_apply none

theorem cfOriginalS2MarkedGround_pos31 : (cfOriginalS2MarkedGround31 F L).val = F.before :=
  (L.marked _).mp (cfOriginalS2MarkedGround_read31 F L)

theorem cfOriginalS2OuterArc_none31
    (a : Fin (b+1-F.aerials.card))
    (v : Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)) :
    (L.outerArc (a,v)).2 = none ↔ v = .inr (cfOriginalS2MarkedGround31 F L) := by
  cases v with
  | inl i => simp [Labels.outerArc]
  | inr i =>
    change (L.og i).map (fun q => (Sum.inr q.val : Vertex b m)) = none ↔
      Sum.inr i = (Sum.inr (cfOriginalS2MarkedGround31 F L) :
        Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1))
    constructor
    · intro hz
      have hi : L.og i = none := by
        cases eq : L.og i with
        | none => rfl
        | some p => rw [eq] at hz; cases hz
      exact congrArg Sum.inr (L.og.injective (hi.trans (cfOriginalS2MarkedGround_read31 F L).symm))
    · intro hi
      have eq : i = cfOriginalS2MarkedGround31 F L := Sum.inr.inj hi
      rw [eq,cfOriginalS2MarkedGround_read31]
      rfl

variable (h : F.Clean)
theorem cfOriginalS2OutsideTarget_none_iff31 (i : CFOriginalS2OutsideAxis31 F L h) :
    (cfOriginalS2OutsidePair31 F L h i).2 = none ↔
      ((cfActualOutsideFactor31 F L h).factor.edge i).2 =
        .inr (cfOriginalS2MarkedGround31 F L) := by
  let a := (cfActualOutsideFactor31 F L h).factor.edge i
  exact cfOriginalS2OuterArc_none31 F L a.1 a.2

#print axioms cfOriginalS2MarkedGround_read31
#print axioms cfOriginalS2MarkedGround_pos31
#print axioms cfOriginalS2OuterArc_none31
#print axioms cfOriginalS2OutsideTarget_none_iff31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
