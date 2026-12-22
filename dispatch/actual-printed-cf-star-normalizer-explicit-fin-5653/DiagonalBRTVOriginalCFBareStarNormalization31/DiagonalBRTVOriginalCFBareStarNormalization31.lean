import HigherReconstruction.HRMarkedCFPrintedWeight31
import HigherReconstruction.HHAngularCFIndex

/-! The canonical one-edge frame is the literal one-ground star.
Its bare integral already determines the scalar image of the full
turn, so equal bare reads on canonical frames need no second
normalization assumption. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend

private theorem cfOneAerialIndex_eq31 (i j : Fin (0+1)) : i = j := by
  have hi : i.val < 1 := i.isLt
  have hj : j.val < 1 := j.isLt
  apply Fin.ext
  omega

private theorem cfOneGroundDst31 (G : Graph 0 1) (e : Slot 0 1) : G.dst e = Sum.inr 0 := by
  cases h : G.dst e with
  | inl i =>
    have hi : (Sum.inl i : Vertex 0 1) = Sum.inl (G.src e) :=
      congrArg Sum.inl (cfOneAerialIndex_eq31 i (G.src e))
    exact (G.proper e (h.trans hi)).elim
  | inr j =>
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    subst j
    first | rfl | exact h

theorem originalCFOneGroundGraph_eq31 (G H : Graph 0 1) : G = H := by
  have hs : G.src = H.src := funext fun e => cfOneAerialIndex_eq31 (G.src e) (H.src e)
  have ht : G.dst = H.dst := funext fun e =>
    (cfOneGroundDst31 G e).trans (cfOneGroundDst31 H e).symm
  cases G with
  | mk src dst proper simple =>
    cases H with
    | mk src' dst' proper' simple' =>
      change src = src' at hs
      change dst = dst' at ht
      cases hs
      cases ht
      rfl

universe z z'
variable {K : Type z} [Field K] [LinearOrder K]
variable {K' : Type z'} [Field K'] [LinearOrder K']
variable {k : Type} [Field k]

theorem originalCF_printedBareOneStar31 (A : Star.Analytic K k) :
    A.scalar (A.chart 0 1 (printedCFDensity31 (Star.graph 1))) = A.scalar A.τ := by
  have hw : (A.volumes 0 1).weight (Star.graph 1) = (1 : k) := by
    simpa using A.graph_weight 1
  have hd : Fintype.card (Slot 0 1) = 1 := by simp [Slot]
  have hq : A.scalar (A.chart 0 1 (printedCFDensity31 (Star.graph 1))) / A.scalar A.τ = (1 : k) := by
    simpa only [originalCFWeight_printed_chart31,hd,pow_one,map_div₀] using hw
  have hn : A.scalar A.τ ≠ 0 := (map_ne_zero A.scalar).mpr A.nonzero
  simpa only [one_mul] using (div_eq_iff hn).mp hq

/-- Compare only the bare chart integrals of each actual canonical
top-frame density, after scalar extension into the same field. This
does not identify arbitrary functions' integrals or impose equality
of normalizers as a second independent hypothesis. -/
abbrev OriginalCFBareFrameRead31 (A : Star.Analytic K k) (B : Star.Analytic K' k) : Prop :=
  ∀ b m (s : Top b m),
    A.scalar (A.chart b m (printedCFDensity31 (frame s))) =
      B.scalar (B.chart b m (printedCFDensity31 (frame s)))

theorem originalCF_scalarTurn_eq_of_sameBareFrame31
    (A : Star.Analytic K k) (B : Star.Analytic K' k) (h : OriginalCFBareFrameRead31 A B) :
    A.scalar A.τ = B.scalar B.τ := by
  have hf : frame (edges (Star.graph 1)) = Star.graph 1 := originalCFOneGroundGraph_eq31 _ _
  have hs := h 0 1 (edges (Star.graph 1))
  rw [hf] at hs
  exact (originalCF_printedBareOneStar31 A).symm.trans (hs.trans (originalCF_printedBareOneStar31 B))

#print axioms originalCFOneGroundGraph_eq31
#print axioms originalCF_printedBareOneStar31
#print axioms originalCF_scalarTurn_eq_of_sameBareFrame31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
end
