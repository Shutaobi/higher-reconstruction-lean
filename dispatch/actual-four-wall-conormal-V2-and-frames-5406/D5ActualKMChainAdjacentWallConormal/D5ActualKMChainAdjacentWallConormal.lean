import HROriginalKMOriginalAdjacentVPair
import D5ActualKMChainSimpleWallParameter
import Mathlib.Tactic.Ring

/-! The literal conormal-coordinate transition at each of the four
adjacent original simple-root walls. Before taking the wall quotient
the defect is exactly the same selected Cartan equation times -q.
This is local algebra, not a claimed global tilting or duality result. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMOriginalAdjacentVPair
open HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

def actualKMChainAdjacentLeftCartan : W4Universal.Cartan K →+* OriginalAdjacentVPair K j :=
  (originalAdjacentVPairLeft K j).comp (eAtCoeff K j.castSucc)

def actualKMChainAdjacentWallRelation : OriginalAdjacentVPair K j :=
  actualKMChainAdjacentLeftCartan K j (MvPolynomial.X (some j.castSucc)) -
    actualKMChainAdjacentLeftCartan K j (MvPolynomial.X (some j.succ))

def actualKMChainAdjacentCartanScalar : OriginalParameters K →+* OriginalAdjacentVPair K j :=
  (actualKMChainAdjacentLeftCartan K j).comp (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom

omit [CharZero K] in
theorem actualKMChainAdjacentWallRelation_same_moment :
    actualKMChainAdjacentCartanScalar K j (actualKMChainSimpleWallEquation K j) =
      actualKMChainAdjacentWallRelation K j := by
  let G := actualKMChainAdjacentLeftCartan K j
  have hx (a : Fin 5) : actualKMChainAdjacentCartanScalar K j (MvPolynomial.X a) =
      G (MvPolynomial.X (some a)) :=
    congrArg (fun z : W4Universal.Cartan K => G z) (MvPolynomial.rename_X _ _)
  rw [actualKMChainSimpleWallEquation, map_sub]
  exact congrArg₂ (fun a b : OriginalAdjacentVPair K j => a-b) (hx j.castSucc) (hx j.succ)

theorem actualKMChainAdjacentConormal_defect :
    originalAdjacentVPairRight K j (qAt K j.succ) =
      (originalAdjacentVPairLeft K j (qAt K j.castSucc)) ^ 2 *
        originalAdjacentVPairLeft K j (pAt K j.castSucc) -
      originalAdjacentVPairLeft K j (qAt K j.castSucc) * actualKMChainAdjacentWallRelation K j := by
  let L := originalAdjacentVPairLeft K j
  let G := actualKMChainAdjacentLeftCartan K j
  have hs : G (ell K j.succ) = G (ell K j.castSucc) - actualKMChainAdjacentWallRelation K j := by
    simp only [G, ell, map_add, actualKMChainAdjacentWallRelation]
    ring
  have hpq : L (pAt K j.castSucc) * L (qAt K j.castSucc) = G (ell K j.castSucc) :=
    (map_mul L _ _).symm.trans (congrArg (fun a : EAt K j.castSucc => L a) (universal_residual_pq K j.castSucc))
  calc
    _ = L (qAt K j.castSucc) * G (ell K j.succ) := originalAdjacentVPair_q_equal K j
    _ = L (qAt K j.castSucc) * (G (ell K j.castSucc) - actualKMChainAdjacentWallRelation K j) :=
      congrArg (fun a : OriginalAdjacentVPair K j => L (qAt K j.castSucc) * a) hs
    _ = _ := by rw [← hpq]; ring

abbrev ActualKMChainAdjacentWallOverlap :=
  OriginalAdjacentVPair K j ⧸ Ideal.span ({actualKMChainAdjacentWallRelation K j} : Set (OriginalAdjacentVPair K j))

def actualKMChainAdjacentWallOverlapRead : OriginalAdjacentVPair K j →+* ActualKMChainAdjacentWallOverlap K j :=
  Ideal.Quotient.mk _

omit [CharZero K] in
theorem actualKMChainAdjacentWallOverlap_kills :
    actualKMChainAdjacentWallOverlapRead K j (actualKMChainAdjacentWallRelation K j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem actualKMChainAdjacentWallConormal_transition :
    actualKMChainAdjacentWallOverlapRead K j (originalAdjacentVPairRight K j (qAt K j.succ)) =
      (actualKMChainAdjacentWallOverlapRead K j (originalAdjacentVPairLeft K j (qAt K j.castSucc))) ^ 2 *
        actualKMChainAdjacentWallOverlapRead K j (originalAdjacentVPairLeft K j (pAt K j.castSucc)) := by
  have h := congrArg (fun a : OriginalAdjacentVPair K j => actualKMChainAdjacentWallOverlapRead K j a)
    (actualKMChainAdjacentConormal_defect K j)
  simpa only [map_sub, map_mul, map_pow, actualKMChainAdjacentWallOverlap_kills, mul_zero, sub_zero] using h

#print axioms actualKMChainAdjacentWallRelation_same_moment
#print axioms actualKMChainAdjacentConormal_defect
#print axioms actualKMChainAdjacentWallConormal_transition
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
