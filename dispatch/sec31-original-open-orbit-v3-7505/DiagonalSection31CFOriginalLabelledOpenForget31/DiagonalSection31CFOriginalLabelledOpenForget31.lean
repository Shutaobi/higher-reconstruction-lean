import HigherReconstruction.HRMarkedCFOriginalAffineOrbitQuotient31

/-! Forget exactly the two labels of one original CF edge. The target is
the same positive-affine open configuration quotient with two aerial
points, or with one aerial point and its ground target. Neither compact
extension nor any admissibility property from another graph is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}

def cf31ForgetAerialConfig (G : Graph b m) (e : Slot b m) (j : Fin (b+1))
    (h : G.dst e = Sum.inl j) (U : CFConfPlus31 K b m) : CFConfPlus31 K 1 0 where
  air := Fin.cases (U.air (G.src e)) (fun _ : Fin 1 => U.air j)
  real i := Fin.elim0 i
  positive i := by
    fin_cases i
    · exact U.positive (G.src e)
    · exact U.positive j
  distinct := by
    have hj : j ≠ G.src e := by
      intro eq
      exact G.proper e (h.trans (congrArg (fun i : Fin (b+1) => (Sum.inl i : Vertex b m)) eq))
    intro i l eq
    fin_cases i <;> fin_cases l
    · rfl
    · exact False.elim (hj (U.distinct eq).symm)
    · exact False.elim (hj (U.distinct eq))
    · rfl
  ordered := by intro i; exact Fin.elim0 i

def cf31ForgetGroundConfig (G : Graph b m) (e : Slot b m) (j : Fin m)
    (U : CFConfPlus31 K b m) : CFConfPlus31 K 0 1 where
  air _ := U.air (G.src e)
  real _ := U.real j
  positive _ := U.positive (G.src e)
  distinct := by
    intro i l _
    apply Fin.ext
    omega
  ordered := by
    intro i l h
    have e : i = l := Fin.ext (by omega)
    exact False.elim ((lt_irrefl l) (e ▸ h))

variable [IsStrictOrderedRing K]

theorem cf31ForgetAerialConfig_act (G : Graph b m) (e : Slot b m) (j : Fin (b+1))
    (h : G.dst e = Sum.inl j) (p : CFPositiveAffine31 K) (U : CFConfPlus31 K b m) :
    cf31ForgetAerialConfig G e j h (cfConfPositiveAffineAct31 p U) =
      cfConfPositiveAffineAct31 p (cf31ForgetAerialConfig G e j h U) := by
  apply CFConfPlus31.ext
  · funext i
    fin_cases i <;> rfl
  · funext i
    exact Fin.elim0 i

theorem cf31ForgetGroundConfig_act (G : Graph b m) (e : Slot b m) (j : Fin m)
    (p : CFPositiveAffine31 K) (U : CFConfPlus31 K b m) :
    cf31ForgetGroundConfig G e j (cfConfPositiveAffineAct31 p U) =
      cfConfPositiveAffineAct31 p (cf31ForgetGroundConfig G e j U) := by
  apply CFConfPlus31.ext <;> rfl

#print axioms cf31ForgetAerialConfig
#print axioms cf31ForgetGroundConfig
#print axioms cf31ForgetAerialConfig_act
#print axioms cf31ForgetGroundConfig_act
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
