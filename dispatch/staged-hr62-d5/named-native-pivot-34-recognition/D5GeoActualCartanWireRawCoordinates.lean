import D5GeoActualCartanUniversalEquation
import HROriginalKMOriginalCartanBase
import Mathlib.Tactic.FinCases

/-! Actual first-wire raw coordinates versus the universal Cartan
hypersurface polynomial coordinates. The parameter scalar is the
one already used by the original contraction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

abbrev CartanAmbient := MvPolynomial (Fin 3) (ActualCartanParameterRing K)

def wireCartanGround : K →+* CartanAmbient K :=
  (MvPolynomial.C : ActualCartanParameterRing K →+* CartanAmbient K).comp MvPolynomial.C

def wireCartanMarks (j : Fin 5) : CartanAmbient K :=
  MvPolynomial.C (actualCartanUniversalRoot K j)

def wireCartanCoeff : HROriginalWireBase.Coeff K →+* CartanAmbient K :=
  MvPolynomial.eval₂Hom (wireCartanGround K) (fun
    | none => -MvPolynomial.X 1
    | some j => wireCartanMarks K j)

theorem wireCartanCoeff_C (a : K) :
    wireCartanCoeff K (MvPolynomial.C a) = wireCartanGround K a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem wireCartanCoeff_z :
    wireCartanCoeff K (HROriginalWireBase.z K) = -MvPolynomial.X 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem wireCartanCoeff_root (j : Fin 5) :
    wireCartanCoeff K (HROriginalWireBase.root K j) = wireCartanMarks K j :=
  MvPolynomial.eval₂Hom_X' _ _ _

def wireCartanRaw (i : K) : HROriginalWireBase.Raw K →+* CartanAmbient K :=
  MvPolynomial.eval₂Hom (wireCartanCoeff K) (fun
    | false => wireCartanGround K i * MvPolynomial.X 0
    | true => -MvPolynomial.X 2)

theorem wireCartanRaw_C (i : K) (c : HROriginalWireBase.Coeff K) :
    wireCartanRaw K i (MvPolynomial.C c) = wireCartanCoeff K c :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem wireCartanRaw_X (i : K) :
    wireCartanRaw K i (HROriginalWireBase.x K) = wireCartanGround K i * MvPolynomial.X 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem wireCartanRaw_Y (i : K) :
    wireCartanRaw K i (HROriginalWireBase.y K) = -MvPolynomial.X 2 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem wireCartanRaw_originalB (i : K) :
    (wireCartanRaw K i).comp (originalBToSurfaceRaw K) =
      (MvPolynomial.C : ActualCartanParameterRing K →+* CartanAmbient K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change wireCartanRaw K i
      (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a))) = _
    simpa only [MvPolynomial.rename_C, wireCartanRaw_C] using wireCartanCoeff_C K a
  · intro j
    change wireCartanRaw K i
      (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j))) = _
    simpa only [MvPolynomial.rename_X, wireCartanRaw_C] using wireCartanCoeff_root K j

def cartanWireGround : K →+* HROriginalWireBase.Raw K :=
  (MvPolynomial.C : HROriginalWireBase.Coeff K →+* HROriginalWireBase.Raw K).comp MvPolynomial.C

def cartanWireRaw (i : K) : CartanAmbient K →+* HROriginalWireBase.Raw K :=
  MvPolynomial.eval₂Hom (originalBToSurfaceRaw K) (fun j : Fin 3 =>
    if j = 0 then -(cartanWireGround K i) * HROriginalWireBase.x K
      else if j = 1 then -MvPolynomial.C (HROriginalWireBase.z K) else -HROriginalWireBase.y K)

theorem cartanWireRaw_C (i : K) (a : ActualCartanParameterRing K) :
    cartanWireRaw K i (MvPolynomial.C a) = originalBToSurfaceRaw K a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem cartanWireRaw_X0 (i : K) :
    cartanWireRaw K i (MvPolynomial.X 0) = -(cartanWireGround K i) * HROriginalWireBase.x K :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem cartanWireRaw_X1 (i : K) :
    cartanWireRaw K i (MvPolynomial.X 1) = -MvPolynomial.C (HROriginalWireBase.z K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem cartanWireRaw_X2 (i : K) :
    cartanWireRaw K i (MvPolynomial.X 2) = -HROriginalWireBase.y K :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem cartanWireRaw_ground (i a : K) :
    cartanWireRaw K i (wireCartanGround K a) = cartanWireGround K a := by
  change cartanWireRaw K i (MvPolynomial.C (MvPolynomial.C a)) = _
  rw [cartanWireRaw_C]
  change MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a)) = _
  rw [MvPolynomial.rename_C]
  rfl

theorem cartanWireRaw_mark (i : K) (j : Fin 5) :
    cartanWireRaw K i (wireCartanMarks K j) = MvPolynomial.C (HROriginalWireBase.root K j) := by
  change cartanWireRaw K i (MvPolynomial.C (MvPolynomial.X j)) = _
  rw [cartanWireRaw_C]
  change MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j)) = _
  rw [MvPolynomial.rename_X]
  rfl

#print axioms wireCartanRaw_originalB
#print axioms cartanWireRaw_X0
#print axioms cartanWireRaw_X1
#print axioms cartanWireRaw_X2
#print axioms cartanWireRaw_ground
#print axioms cartanWireRaw_mark
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
