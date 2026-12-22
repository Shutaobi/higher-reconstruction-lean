import HigherReconstruction.DiagonalBRTVNativeChainConeShiftGrade31

/-! Native differential compatibility of the signed two-slot comparison.
Both off-diagonal and lower-row signs are computed on the literal components. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeChainConeShiftGrade_comm31 {A B : BoundedCoh R}
    (f : A ⟶ B) (r i : ℤ)
    (x : (chainCone31 (actualNativeConeShiftMap31 f r)).cochain.X i) :
    (nativeShift31 (chainCone31 f) r).cochain.d i
      (actualNativeChainConeShiftGradeIso31 f r i x) =
      actualNativeChainConeShiftGradeIso31 f r (i+1)
        ((chainCone31 (actualNativeConeShiftMap31 f r)).cochain.d i x) := by
  change B.cochain.X (i+r) × A.cochain.X ((i+1)+r) at x
  rcases x with ⟨b,a⟩
  let g : Chain A.cochain B.cochain := f
  let e := actualNativeConeShiftIndex31 i r
  let e' := actualNativeConeShiftIndex31 (i+1) r
  let c : A.cochain.X ((i+r)+1) :=
    degreeSign R r • castComponent A e.symm a
  have hT : (nativeShift31 (chainCone31 f) r).cochain.d i (b,c) =
      degreeSign R r •
        (castComponent B e (B.cochain.d (i+r) b + g.app ((i+r)+1) c),
          castComponent A (congrArg (fun t : ℤ => t+1) e) (-A.cochain.d ((i+r)+1) c)) := by
    rw [actualNativeConeShift_shift_d31, actualNativeConeShift_cone_d31,
      actualNativeConeShift_cone_cast31]
  have hS : (chainCone31 (actualNativeConeShiftMap31 f r)).cochain.d i (b,a) =
      (@Add.add (B.cochain.X ((i+1)+r)) _
        ((nativeShift31 B r).cochain.d i b) (g.app ((i+1)+r) a),
        -(nativeShift31 A r).cochain.d (i+1) a) :=
    actualNativeConeShift_cone_d31 (actualNativeConeShiftMap31 f r) i b a
  rw [actualNativeChainConeShiftGradeIso_apply31 f r i b a]
  change (nativeShift31 (chainCone31 f) r).cochain.d i (b,c) = _
  rw [hT, hS, actualNativeChainConeShiftGradeIso_apply31]
  apply Prod.ext
  · change degreeSign R r • castComponent B e
        (B.cochain.d (i+r) b + g.app ((i+r)+1)
          (degreeSign R r • castComponent A e.symm a)) =
      @Add.add (B.cochain.X ((i+1)+r)) _
        ((nativeShift31 B r).cochain.d i b) (g.app ((i+1)+r) a)
    rw [actualNativeConeShift_shift_d31 B r i b]
    simp only [map_add, map_smul, smul_add, smul_smul, actualNativeConeShift_sign_sq31,
      one_smul, ← actualNativeConeShift_chain_cast31 (A:=A) (B:=B) g,
      castComponent_trans, actualNativeConeShift_cast_loop31]
    rfl
  · change degreeSign R r • castComponent A (congrArg (fun t : ℤ => t+1) e)
        (-A.cochain.d ((i+r)+1) (degreeSign R r • castComponent A e.symm a)) =
      degreeSign R r • castComponent A e'.symm (-(nativeShift31 A r).cochain.d (i+1) a)
    rw [actualNativeConeShift_shift_d31 A r (i+1) a]
    simp only [map_neg, map_smul, smul_neg, smul_smul, actualNativeConeShift_sign_sq31,
      one_smul, castComponent_d, castComponent_trans, actualNativeConeShift_cast_loop31]

#print axioms actualNativeChainConeShiftGrade_comm31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
