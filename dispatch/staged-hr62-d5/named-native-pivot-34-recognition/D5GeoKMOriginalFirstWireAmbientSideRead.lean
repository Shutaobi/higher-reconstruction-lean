import HROriginalKMWireBase
import D5GeoKMWireSideBaseChange

/-! The common polynomial reader into a one-variable side of the same
original wire: the extra slot goes to its chart coordinate, all other
coordinates remain the original surface variables. This is before
descent, so it applies to the original reciprocal U without inverting V. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireSideRead
open HROriginalWireBase WireSideBaseChange
universe u
variable (K : Type u) [Field K]
variable (d : KMOverlap.Side (HROriginalWireBase.Surface K))

def originalWireSideRawWire : Raw K →+* Chart d :=
  (sideBase d).comp (Ideal.Quotient.mk (EquationIdeal K))

private def originalWireSideVar : OldUParam → Chart d
  | .v => coord d
  | .z => originalWireSideRawWire K d (MvPolynomial.C (z K))
  | .root j => originalWireSideRawWire K d (MvPolynomial.C (root K j))

def originalWireSideAmbientCoeff : OldUBase K →+* Chart d :=
  MvPolynomial.eval₂Hom (((originalWireSideRawWire K d).comp MvPolynomial.C).comp MvPolynomial.C)
    (originalWireSideVar K d)

theorem originalWireSideAmbientCoeff_k (a : K) :
    originalWireSideAmbientCoeff K d (MvPolynomial.C a) =
      originalWireSideRawWire K d (MvPolynomial.C (MvPolynomial.C a)) :=
  MvPolynomial.eval₂Hom_C _ _ _
theorem originalWireSideAmbientCoeff_u :
    originalWireSideAmbientCoeff K d (oldUV K) = coord d :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem originalWireSideAmbientCoeff_z :
    originalWireSideAmbientCoeff K d (oldUZ K) = originalWireSideRawWire K d (MvPolynomial.C (z K)) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem originalWireSideAmbientCoeff_root (j : Fin 5) :
    originalWireSideAmbientCoeff K d (oldURoot K j) = originalWireSideRawWire K d (MvPolynomial.C (root K j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem originalWireSideAmbientCoeff_inWire (a : Coeff K) :
    originalWireSideAmbientCoeff K d (coeffInAmbient K a) =
      originalWireSideRawWire K d (MvPolynomial.C a) := by
  have h : (originalWireSideAmbientCoeff K d).comp (coeffInAmbient K) =
      (originalWireSideRawWire K d).comp MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change originalWireSideAmbientCoeff K d (coeffInAmbient K (MvPolynomial.C k)) = _
      rw [coeffInAmbient, MvPolynomial.eval₂Hom_C, originalWireSideAmbientCoeff_k]
      rfl
    · intro j
      cases j with
      | none =>
        change originalWireSideAmbientCoeff K d (coeffInAmbient K (z K)) =
          originalWireSideRawWire K d (MvPolynomial.C (z K))
        have hz : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
        rw [hz, originalWireSideAmbientCoeff_z]
      | some k =>
        change originalWireSideAmbientCoeff K d (coeffInAmbient K (root K k)) =
          originalWireSideRawWire K d (MvPolynomial.C (root K k))
        have hk : coeffInAmbient K (root K k) = oldURoot K k := MvPolynomial.eval₂Hom_X' _ _ _
        rw [hk, originalWireSideAmbientCoeff_root]
  exact DFunLike.congr_fun h a

def originalWireSideAmbientRead : FirstUProduct K →+* Chart d :=
  MvPolynomial.eval₂Hom (originalWireSideAmbientCoeff K d) (fun
    | false => originalWireSideRawWire K d (x K)
    | true => originalWireSideRawWire K d (y K))

theorem originalWireSideAmbientRead_C (a : OldUBase K) :
    originalWireSideAmbientRead K d (MvPolynomial.C a) = originalWireSideAmbientCoeff K d a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalWireSideAmbientRead_X (j : Bool) :
    originalWireSideAmbientRead K d (MvPolynomial.X j) = originalWireSideRawWire K d (MvPolynomial.X j) := by
  cases j
  · exact MvPolynomial.eval₂Hom_X' _ _ _
  · exact MvPolynomial.eval₂Hom_X' _ _ _

theorem originalWireSideAmbientRead_inWire (a : Raw K) :
    originalWireSideAmbientRead K d (rawInAmbient K a) = originalWireSideRawWire K d a := by
  have h : (originalWireSideAmbientRead K d).comp (rawInAmbient K) = originalWireSideRawWire K d := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change originalWireSideAmbientRead K d (rawInAmbient K (MvPolynomial.C z)) = _
      rw [rawInAmbient, MvPolynomial.map_C, originalWireSideAmbientRead_C, originalWireSideAmbientCoeff_inWire]
    · intro j
      change originalWireSideAmbientRead K d (rawInAmbient K (MvPolynomial.X j)) = _
      rw [rawInAmbient, MvPolynomial.map_X, originalWireSideAmbientRead_X]
  exact DFunLike.congr_fun h a

#print axioms originalWireSideAmbientCoeff_u
#print axioms originalWireSideAmbientRead_X
#print axioms originalWireSideAmbientRead_inWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireSideRead
