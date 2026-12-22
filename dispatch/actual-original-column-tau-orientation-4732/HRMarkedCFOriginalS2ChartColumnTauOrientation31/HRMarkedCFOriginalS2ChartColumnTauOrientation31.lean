import HigherReconstruction.HRMarkedCFOriginalS2FixedColourEnumSign31
import HigherReconstruction.HRMarkedCFRealFaceCanonicalRestriction31

/-! The actual S2 measured chart and the original grouped tau use
the same original arc labels. Replace the grouped row axes by the
chart's actual columns; their permutations are conjugate through
the literal original arc equivalence. This is the combinatorial
row orientation only, not the face-normal Stokes sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean) (V : F.Local (K:=K))

def cfOriginalS2ChartColumnOrd31 (C : Local.CFRealFaceActualColumns31 F L h V) :
    Fin G.arcs.card ≃ ↥G.arcs :=
  ((cfOriginalS2GroupedOrd31 F L h).trans (cfRealActualAxes31 F L h).symm).trans C.axes

omit [LinearOrder K] in
theorem cfOriginalS2ChartColumnPermSign31 (C : Local.CFRealFaceActualColumns31 F L h V) :
    Equiv.Perm.sign (cfActualEnumPermutation31 (cfOriginalS2GroupedOrd31 F L h)
      (cfOriginalS2ChartColumnOrd31 F L h V C)) =
    Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h V C) := by
  let E := cfRealActualAxes31 F L h
  let g := cfOriginalS2GroupedOrd31 F L h
  refine Equiv.Perm.sign_eq_sign_of_equiv _ _ E.symm (fun a => ?_)
  change E.symm (C.axes (E.symm (g (g.symm a)))) = E.symm (C.axes (E.symm a))
  rw [g.apply_symm_apply]

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [LinearOrder K] in
theorem cfOriginalS2ChartColumnTau_sign31 (C : Local.CFRealFaceActualColumns31 F L h V)
    (P : Palette k I) (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)
    (hs : Small s) (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    cfActualArcFixedColourWeight31 P s d x
      (cfOriginalS2RefilledColouredOrder31 F L h (cfOriginalS2ChartColumnOrd31 F L h V C) u c) =
      ((Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h V C) : ℤ):k) •
        cfActualArcFixedColourWeight31 P s d x
          (cfOriginalS2RefilledColouredOrder31 F L h (cfOriginalS2GroupedOrd31 F L h) u c) := by
  have e := cfOriginalS2FixedColourEnum_sign31 F L h P s d x hs (cfOriginalS2GroupedOrd31 F L h)
    (cfOriginalS2ChartColumnOrd31 F L h V C) u c
  rw [cfOriginalS2ChartColumnPermSign31 F L h V C] at e
  exact e

omit [LinearOrder K] in
theorem cfOriginalS2ChartColumnTau_orient31 (C : Local.CFRealFaceActualColumns31 F L h V)
    (P : Palette k I) (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)
    (hs : Small s) (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    ((Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h V C) : ℤ):k) •
      cfActualArcFixedColourWeight31 P s d x
        (cfOriginalS2RefilledColouredOrder31 F L h (cfOriginalS2ChartColumnOrd31 F L h V C) u c) =
      cfActualArcFixedColourWeight31 P s d x
        (cfOriginalS2RefilledColouredOrder31 F L h (cfOriginalS2GroupedOrd31 F L h) u c) := by
  rw [cfOriginalS2ChartColumnTau_sign31 F L h V C P s d x hs u c]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h V C)) with w | w
  · simp [w]
  · simp [w]

#print axioms cfOriginalS2ChartColumnPermSign31
#print axioms cfOriginalS2ChartColumnTau_sign31
#print axioms cfOriginalS2ChartColumnTau_orient31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
