import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The same signed [1] on native bounded complexes is compatible with
the actual chain-homotopy relation used to construct Kbounded. These
are the original cochains and quotient functor, not the final Test-Dist. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeHomotopy_shiftOne31 {A B : BoundedCoh R} (f g : A ⟶ B)
    (h : homotopyRel R f g) :
    homotopyRel R ((nativeShiftBoundedFunctor31 R 1).map f)
      ((nativeShiftBoundedFunctor31 R 1).map g) := by
  obtain ⟨H,hH⟩ := h
  refine ⟨fun i => -(H (i+1)),?_⟩
  intro i x
  change A.cochain.X ((i+1)+1) at x
  have hb : (nativeShift31 B 1).cochain.d i (-(H (i+1) x)) =
      B.cochain.d (i+1) (H (i+1) x) := by
    rw [actualNativeShiftOneSigned_d31 B i, map_neg, neg_neg]
  have ha : -(H ((i+1)+1) ((nativeShift31 A 1).cochain.d (i+1) x)) =
      H ((i+1)+1) (A.cochain.d ((i+1)+1) x) := by
    rw [actualNativeShiftOneSigned_d31 A (i+1) x, map_neg, neg_neg]
  change f.app ((i+1)+1) x - g.app ((i+1)+1) x =
    @Add.add (B.cochain.X ((i+1)+1)) _
      ((nativeShift31 B 1).cochain.d i (-(H (i+1) x)))
      (-(H ((i+1)+1) ((nativeShift31 A 1).cochain.d (i+1) x)))
  rw [hb,ha]
  exact hH (i+1) x

private theorem actualNativeKbShiftOne_respects31 {A B : BoundedCoh R} {f g : A ⟶ B}
    (h : homotopyRel R f g) :
    (nativeShiftBoundedFunctor31 R 1 ⋙ chainToKb R).map f =
      (nativeShiftBoundedFunctor31 R 1 ⋙ chainToKb R).map g :=
  (chainToKb_map_eq_iff ((nativeShiftBoundedFunctor31 R 1).map f)
    ((nativeShiftBoundedFunctor31 R 1).map g)).mpr (actualNativeHomotopy_shiftOne31 f g h)

def actualNativeKbShiftOne31 (R : Type u) [CommRing R] :
    Kbounded R ⥤ Kbounded R :=
  CategoryTheory.Quotient.lift (homotopyRel R)
    (nativeShiftBoundedFunctor31 R 1 ⋙ chainToKb R)
    (fun _ _ _ _ h => actualNativeKbShiftOne_respects31 h)

theorem actualNativeKbShiftOne_fac31 (R : Type u) [CommRing R] :
    chainToKb R ⋙ actualNativeKbShiftOne31 R =
      nativeShiftBoundedFunctor31 R 1 ⋙ chainToKb R :=
  CategoryTheory.Quotient.lift_spec (homotopyRel R)
    (nativeShiftBoundedFunctor31 R 1 ⋙ chainToKb R)
    (fun _ _ _ _ h => actualNativeKbShiftOne_respects31 h)

#print axioms actualNativeHomotopy_shiftOne31
#print axioms actualNativeKbShiftOne31
#print axioms actualNativeKbShiftOne_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
