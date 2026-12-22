import HigherReconstruction.HRMarkedCFActualArcPrefixDebit31

/-! Actual crossing phase readback after one literal earlier edge.
The additional pair term includes the earlier target crossing the
source body of the later edge. This is the original signed tau
phase before any permutation or integration argument. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}

def cfActualArcDebitPair31 (a f : Arc b m) (r t : Option I) : ℤ :=
  axisDegree r * cfActualArcDebitAt31 f t a.2 +
    (1-axisDegree r) * (cfActualArcDebitAt31 f t (.inl a.1) +
      if f.2 = (.inl a.1 : Vertex b m) then axisDegree t else 0)

theorem cfActualArcCrossSpend31 (a f : Arc b m) (r t : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (h : 0<s (f.1,t)) :
    cfActualArcCrossSign31 a r (remaining s (f.1,t)) (cfActualArcBody31 f t d) =
      cfActualArcCrossSign31 a r s d + cfActualArcDebitPair31 a f r t := by
  simp only [cfActualArcCrossSign31]
  rw [cfActualArcPrefixSpend31 f t s d h a.2,
    cfActualArcBody_comm31 a f r t d,
    cfActualArcPrefixSpend31 f t s (cfActualArcBody31 a r d) h (.inl a.1)]
  have he : cfActualArcBody31 f t (cfActualArcBody31 a r d) (.inl a.1) =
      cfActualArcBody31 a r d (.inl a.1) -
        (if f.2 = (.inl a.1 : Vertex b m) then axisDegree t else 0) := rfl
  rw [he,cfActualArcDebitPair31]
  ring

#print axioms cfActualArcCrossSpend31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
