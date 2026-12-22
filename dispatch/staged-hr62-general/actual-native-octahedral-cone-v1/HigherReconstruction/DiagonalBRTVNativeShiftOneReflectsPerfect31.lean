import HigherReconstruction.DiagonalBRTVNativePerfectShiftOne31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! The actual one-slot signed suspension is reflected by the genuine
integral shift by -1. The two different indexing conventions are
connected by the same native component casts. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

private theorem oneBackIdx31 (i : ℤ) : (i+(-1))+1 = i := by omega

private theorem shiftOneCast31 (A : BoundedCoh R) {i j : ℤ} (h : i=j)
    (x : A.cochain.X (i+1)) :
    castComponent (shiftOne31 A) h x = castComponent A (congrArg (fun n : ℤ => n+1) h) x := by
  cases h
  rfl

private theorem perfectShiftMinusOneSign31 : degreeSign R (-1) = -1 := by
  norm_num [degreeSign]

def nativeShiftOneUndoMap31 (A : BoundedCoh R) : nativeShift31 (shiftOne31 A) (-1) ⟶ A :=
  (show Chain (nativeShift31 (shiftOne31 A) (-1)).cochain A.cochain from {
    app i := castComponent A (oneBackIdx31 i)
    comm i x := by
      have e : (i+(-1))+1 = (i+1)+(-1) := by omega
      change A.cochain.d i (castComponent A (oneBackIdx31 i) x) =
        castComponent A (oneBackIdx31 (i+1)) (degreeSign R (-1) •
          castComponent (shiftOne31 A) e (-A.cochain.d ((i+(-1))+1) x))
      simp only [castComponent_d, perfectShiftMinusOneSign31, neg_one_smul, shiftOneCast31,
        map_neg, neg_neg, castComponent_trans] })

private theorem nativeShiftCastBij31 (A : BoundedCoh R) {i j : ℤ} (h : i=j) :
    Function.Bijective (castComponent A h) := by
  cases h
  exact Function.bijective_id

theorem nativeShiftOneUndo_quasi31 (A : BoundedCoh R) :
    (quasiIso R) (nativeShiftOneUndoMap31 A) := by
  let X := nativeShift31 (shiftOne31 A) (-1)
  let F : X ⟶ A := nativeShiftOneUndoMap31 A
  have hb (i : ℤ) : Function.Bijective (F.app i) := nativeShiftCastBij31 A (oneBackIdx31 i)
  constructor
  · intro i a ha
    obtain ⟨x,hx⟩ := (hb (i+1)).surjective a
    refine ⟨x,?_,0,?_⟩
    · apply (hb (i+1+1)).injective
      change F.app (i+1+1) (X.cochain.d (i+1) x) = F.app (i+1+1) 0
      rw [← F.comm, hx, ha, map_zero]
    · change F.app (i+1) x + A.cochain.d i 0 = a
      rw [hx,map_zero,add_zero]
  · rintro i x _ ⟨b,hbdy⟩
    obtain ⟨w,hw⟩ := (hb i).surjective b
    refine ⟨w,(hb (i+1)).injective ?_⟩
    change F.app (i+1) (X.cochain.d i w) = F.app (i+1) x
    rw [← F.comm,hw]
    exact hbdy

theorem nativePerfectK_shiftOne_iff31 (A : BoundedCoh R) :
    nativePerfectK31 R (shiftOne31 A) ↔ nativePerfectK31 R A := by
  constructor
  · intro h
    let f := nativeShiftOneUndoMap31 A
    letI : IsIso ((qAc R).map f) := qAc_inverts f (nativeShiftOneUndo_quasi31 A)
    exact (nativePerfectK31_iff_of_derivedIso (asIso ((qAc R).map f))).mp
      (nativePerfectK_shift31 (-1) h)
  · intro h
    obtain ⟨P,hP,⟨e⟩⟩ := h
    exact ⟨shiftOne31 P,shiftOne31_projective hP,⟨
      (shiftOneDerivedObjIso31 R P).symm.trans
        (((shiftOneDerived31 R).mapIso e).trans (shiftOneDerivedObjIso31 R A))⟩⟩

#print axioms nativeShiftOneUndo_quasi31
#print axioms nativePerfectK_shiftOne_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
