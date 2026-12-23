import HigherReconstruction.PaperJoins.Sec053LiteralOriginalParameterMarkedHHSquare

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry ResidueDual
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
attribute [local instance] cechKModule51
universe u
variable {k R M D : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (F : Parameter k (Stable R M) D)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8500 in
/-- The ordinary bimodule on the literal H-zero full dual in
literalOriginalCechHHMark53 really is the paper's opposite sandwich:
(v ↦ y v x), dualized.  It is not an arbitrary transported action. -/
theorem literalReindexedOrdinarySandwich53 :
    let aa := actual (T:=R) (M:=M) k
    let g := omegaOnUnreducedCech51 AlgEquiv.refl F l
    let d := originalStableToH0Dual51 (R:=R) (M:=M) k l.t
    let j := g.trans d
    letI := FullDualHH.centreRead53 (Subring.center D) j
    let b := FullDualHH.actionsRead53 (F.reindex aa).actions j
    ∀ (x y : (C R M).A k) (w : originalCechOmega51 k R ((C R M).A k) l.t),
    b.right (b.left x w) y = cechDualAct51 k R ((C R M).A k) l.t
      ((LinearMap.mulLeft R y).comp (LinearMap.mulRight R x)) w := by
  intro aa g d j act x y w
  let z := j.symm w
  let xs := aa.symm x
  let ys := aa.symm y
  let va := (LinearMap.mulLeft R ys).comp (LinearMap.mulRight R xs)
  let vb := (LinearMap.mulLeft R y).comp (LinearMap.mulRight R x)
  have preg : g (Omega.right (F.q ys) (Omega.left (F.q xs) z)) =
      cechDualAct51 k R (Stable R M) l.t va (g z) := by
    apply LinearMap.ext
    intro v
    exact omegaOnUnreducedCech_both51 AlgEquiv.refl F l xs ys z v
  have hd := originalStableToH0Dual_both51 (R:=R) (M:=M) k l.t x y (g z)
  change d (cechDualAct51 k R (Stable R M) l.t va (g z)) =
    cechDualAct51 k R ((C R M).A k) l.t vb (d (g z)) at hd
  have hj : d (g z) = w := j.apply_symm_apply w
  calc
    _ = d (g (Omega.right (F.q ys) (Omega.left (F.q xs) z))) := by
      change j (Omega.right (F.q ys) (j.symm (j (Omega.left (F.q xs) z)))) = _
      exact congrArg (fun t => j (Omega.right (F.q ys) t))
        (j.symm_apply_apply (Omega.left (F.q xs) z))
    _ = d (cechDualAct51 k R (Stable R M) l.t va (g z)) := congrArg d preg
    _ = cechDualAct51 k R ((C R M).A k) l.t vb (d (g z)) := hd
    _ = _ := congrArg (cechDualAct51 k R ((C R M).A k) l.t vb) hj

#print axioms literalReindexedOrdinarySandwich53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
