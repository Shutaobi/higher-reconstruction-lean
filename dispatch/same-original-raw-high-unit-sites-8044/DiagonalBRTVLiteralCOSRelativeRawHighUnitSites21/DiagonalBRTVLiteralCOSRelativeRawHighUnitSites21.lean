import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawUnitRead21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceNeighborCancel21

/-! Strict operations at a chosen actual unit occurrence, in the old
matrix endpoints. The interior cancellation takes place in raw finite
words before any normalization or absorption quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeRawOps_leftUnitAt21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i : Slot.{0}) (a : Sigma (relativeRawDegreeIndex21 S))
    (h : S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm a) = i) :
    relativeRawOps21 S m [relativeRawUnitLetter21 S i,a] = Finsupp.single a (-1) := by
  simpa only [Equiv.apply_symm_apply, h] using
    relativeRawOps_leftUnit21 S st ((relativeRawLabelEquiv21 S).symm a)

theorem relativeRawOps_rightUnitAt21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i : Slot.{0}) (a : Sigma (relativeRawDegreeIndex21 S))
    (h : S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm a) = i) :
    relativeRawOps21 S m [a,relativeRawUnitLetter21 S i] =
      Finsupp.single a (koszulSign K (susp (relativeRawDegreeIndex21 S) a)) := by
  have hg : S.labels.degree ((relativeRawLabelEquiv21 S).symm a) =
      susp (relativeRawDegreeIndex21 S) a :=
    (relativeRawLabelEquiv_degree21 S _).symm.trans
      (congrArg (susp (relativeRawDegreeIndex21 S)) ((relativeRawLabelEquiv21 S).apply_symm_apply a))
  simpa only [Equiv.apply_symm_apply, h, hg] using
    relativeRawOps_rightUnit21 S st ((relativeRawLabelEquiv21 S).symm a)

theorem relativeRawOps_highUnit_zero21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i : Slot.{0}) (w : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : relativeRawUnitLetter21 S i ∈ w) (hn : w.length ≠ 2) :
    relativeRawOps21 S m w = 0 := by
  have hm : S.unitLabel i ∈ w.map (relativeRawLabelEquiv21 S).symm :=
    List.mem_map.mpr ⟨relativeRawUnitLetter21 S i,h,(relativeRawLabelEquiv21 S).symm_apply_apply _⟩
  have hl : (w.map (relativeRawLabelEquiv21 S).symm).length ≠ 2 := by
    simpa only [List.length_map] using hn
  rw [relativeRawOps21, st.vanish _ ⟨i,hm⟩ hl, Finsupp.mapDomain_zero]

theorem relativeRawInteriorUnitCancel21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i : Slot.{0}) (l r : List (Sigma (relativeRawDegreeIndex21 S)))
    (a b : Sigma (relativeRawDegreeIndex21 S))
    (ha : S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm a) = i)
    (hb : S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm b) = i) :
    let u := relativeRawUnitLetter21 S i
    insertAt (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) (l,[a,u],b::r) +
      insertAt (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) (l++[a],[u,b],r) = 0 := by
  dsimp only
  let g := susp (relativeRawDegreeIndex21 S)
  let u := relativeRawUnitLetter21 S i
  have hr := relativeRawOps_rightUnitAt21 S st i a ha
  have hl := relativeRawOps_leftUnitAt21 S st i b hb
  have hw : ((l++[a])++[b])++r = (l++[a])++(b::r) :=
    List.append_assoc (l++[a]) [b] r
  have hs : degree g [a] = g a := by simp [degree]
  have hd : degree g (l++[a]) = degree g l + g a :=
    (degree_append g l [a]).trans (congrArg (degree g l + ·) hs)
  rw [cosInsertAt_single_coefficient21 (relativeRawOps21 S m) l [a,u] (b::r) a _ hr,
    cosInsertAt_single_coefficient21 (relativeRawOps21 S m) (l++[a]) [u,b] r b (-1) hl,
    hw, hd, koszulSign_add, mul_neg_one, neg_smul, add_neg_cancel]

#print axioms relativeRawOps_leftUnitAt21
#print axioms relativeRawOps_rightUnitAt21
#print axioms relativeRawOps_highUnit_zero21
#print axioms relativeRawInteriorUnitCancel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
