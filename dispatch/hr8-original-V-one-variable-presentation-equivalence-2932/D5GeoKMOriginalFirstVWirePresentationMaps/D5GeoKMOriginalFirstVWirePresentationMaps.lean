import D5GeoKMOriginalFirstVWireSide
import D5GeoKMWireSideBaseChange

/-! The two actual ring maps between the original first V cut and the
one-variable wire-side chart over the same original surface. Both
read X̂, Ŷ, Ẑ, all marked roots, and the same ratio U, before the arc. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open HROriginalWireBase WireSideBaseChange
universe u
variable (K : Type u) [Field K]

abbrev OriginalVOneVarChart := Chart (originalVWireSide K)

def originalVOneVarToCut : OriginalVOneVarChart K →+* FirstVProductCut K :=
  sideLift (originalVWireSide K) (vRead K) (originalVSurface_ratio K)
    (originalVSurface_firstCut_relA K) (originalVSurface_firstCut_relD K)

theorem originalVOneVarToCut_coeff (a : HROriginalWireBase.Surface K) :
    originalVOneVarToCut K (sideBase (originalVWireSide K) a) = vRead K a :=
  sideLift_C (originalVWireSide K) _ _ _ _ a
theorem originalVOneVarToCut_ratio :
    originalVOneVarToCut K (coord (originalVWireSide K)) = originalVSurface_ratio K :=
  sideLift_X (originalVWireSide K) _ _ _ _

def originalVOneVarRawWire : Raw K →+* OriginalVOneVarChart K :=
  (sideBase (originalVWireSide K)).comp (Ideal.Quotient.mk (EquationIdeal K))

private def originalVOneVarVar : OldUParam → OriginalVOneVarChart K
  | .v => coord (originalVWireSide K)
  | .z => originalVOneVarRawWire K (MvPolynomial.C (z K))
  | .root j => originalVOneVarRawWire K (MvPolynomial.C (root K j))

def originalVOneVarAmbientCoeff : OldUBase K →+* OriginalVOneVarChart K :=
  MvPolynomial.eval₂Hom (((originalVOneVarRawWire K).comp MvPolynomial.C).comp MvPolynomial.C)
    (originalVOneVarVar K)

theorem originalVOneVarAmbientCoeff_k (a : K) :
    originalVOneVarAmbientCoeff K (MvPolynomial.C a) =
      originalVOneVarRawWire K (MvPolynomial.C (MvPolynomial.C a)) :=
  MvPolynomial.eval₂Hom_C _ _ _
theorem originalVOneVarAmbientCoeff_u :
    originalVOneVarAmbientCoeff K (oldUV K) = coord (originalVWireSide K) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem originalVOneVarAmbientCoeff_z :
    originalVOneVarAmbientCoeff K (oldUZ K) = originalVOneVarRawWire K (MvPolynomial.C (z K)) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem originalVOneVarAmbientCoeff_root (j : Fin 5) :
    originalVOneVarAmbientCoeff K (oldURoot K j) = originalVOneVarRawWire K (MvPolynomial.C (root K j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem originalVOneVarAmbientCoeff_inWire (a : Coeff K) :
    originalVOneVarAmbientCoeff K (coeffInAmbient K a) =
      originalVOneVarRawWire K (MvPolynomial.C a) := by
  have h : (originalVOneVarAmbientCoeff K).comp (coeffInAmbient K) =
      (originalVOneVarRawWire K).comp MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change originalVOneVarAmbientCoeff K (coeffInAmbient K (MvPolynomial.C k)) = _
      rw [coeffInAmbient, MvPolynomial.eval₂Hom_C, originalVOneVarAmbientCoeff_k]
      rfl
    · intro j
      cases j with
      | none =>
        change originalVOneVarAmbientCoeff K (coeffInAmbient K (z K)) =
          originalVOneVarRawWire K (MvPolynomial.C (z K))
        have hz : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
        rw [hz, originalVOneVarAmbientCoeff_z]
      | some k =>
        change originalVOneVarAmbientCoeff K (coeffInAmbient K (root K k)) =
          originalVOneVarRawWire K (MvPolynomial.C (root K k))
        have hk : coeffInAmbient K (root K k) = oldURoot K k := MvPolynomial.eval₂Hom_X' _ _ _
        rw [hk, originalVOneVarAmbientCoeff_root]
  exact DFunLike.congr_fun h a

def originalVOneVarAmbientRead : FirstUProduct K →+* OriginalVOneVarChart K :=
  MvPolynomial.eval₂Hom (originalVOneVarAmbientCoeff K) (fun
    | false => originalVOneVarRawWire K (x K)
    | true => originalVOneVarRawWire K (y K))

theorem originalVOneVarAmbientRead_C (a : OldUBase K) :
    originalVOneVarAmbientRead K (MvPolynomial.C a) = originalVOneVarAmbientCoeff K a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalVOneVarAmbientRead_X (j : Bool) :
    originalVOneVarAmbientRead K (MvPolynomial.X j) = originalVOneVarRawWire K (MvPolynomial.X j) := by
  cases j
  · exact MvPolynomial.eval₂Hom_X' _ _ _
  · exact MvPolynomial.eval₂Hom_X' _ _ _

theorem originalVOneVarAmbientRead_inWire (a : Raw K) :
    originalVOneVarAmbientRead K (rawInAmbient K a) = originalVOneVarRawWire K a := by
  have h : (originalVOneVarAmbientRead K).comp (rawInAmbient K) = originalVOneVarRawWire K := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change originalVOneVarAmbientRead K (rawInAmbient K (MvPolynomial.C z)) = _
      rw [rawInAmbient, MvPolynomial.map_C, originalVOneVarAmbientRead_C, originalVOneVarAmbientCoeff_inWire]
    · intro j
      change originalVOneVarAmbientRead K (rawInAmbient K (MvPolynomial.X j)) = _
      rw [rawInAmbient, MvPolynomial.map_X, originalVOneVarAmbientRead_X]
  exact DFunLike.congr_fun h a

#print axioms originalVOneVarToCut_coeff
#print axioms originalVOneVarToCut_ratio
#print axioms originalVOneVarAmbientRead_inWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
