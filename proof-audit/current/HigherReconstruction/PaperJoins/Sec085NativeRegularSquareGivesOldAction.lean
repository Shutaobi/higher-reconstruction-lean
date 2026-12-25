import HigherReconstruction.PaperJoins.Sec085NativeStrictLiftInChosenOldPerfectSource

/-! Equality of the marked old action is a consequence of the honest RLP
square on all homogeneous chains, including the contracting generator and
the entire original coefficient algebra; no target read-map port. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita
open Periodic.Cat
open TableHomLift31 (componentEquiv liftCochain)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {D : AlgebraDG k} {P Y : Periodic.Cat.World.{0,1} k}

theorem actualKellerOneObjectActionsAgreeOnAllHomogeneous85
    (a b : KellerOneObjectAction85 D Y) (pt : a.pt = b.pt)
    (h : ∀ (n : ℤ) (x : D.W n), HEq (a.act.alg x.val) (b.act.alg x.val)) : a = b := by
  rcases a with ⟨X,s⟩
  rcases b with ⟨Z,t⟩
  change X = Z at pt
  subst Z
  have e : s = t := by
    apply StrictDG.ext
    intro b
    refine actualChainsFiniteHomogeneousInduction85 D.W D.valid.grading
      (fun z => s.alg z = t.alg z) ?_ ?_ ?_ b
    · exact (map_zero s.alg).trans (map_zero t.alg).symm
    · intro n y
      exact eq_of_heq (h n y)
    · intro l r hl hr
      exact (map_add s.alg l r).trans ((congrArg₂ (· + ·) hl hr).trans (map_add t.alg l r).symm)
  cases e
  rfl

private theorem actualRawValuesOfNativeLiftedComponentHEq85
    {X Z : Y.O} (h : X = Z) {n : ℤ}
    {x : (liftCochain (Y.B.chain.table.hom X X)).X n}
    {z : (liftCochain (Y.B.chain.table.hom Z Z)).X n}
    (eqc : HEq x z) : HEq x.down.val z.down.val := by
  cases h
  exact heq_of_eq (congrArg (fun v : (liftCochain (Y.B.chain.table.hom X X)).X n => v.down.val)
    (eq_of_heq eqc))

theorem actualOriginalKellerRegularSquareOnOldAction85
    (a : KellerOneObjectAction85 D P) (psi : KellerOneObjectAction85 D Y)
    (g : nativeOriginalLiftedWorld85 P ⟶ nativeOriginalLiftedWorld85 Y)
    (fac : nativeLiftedMarkedBoothAction85 a ≫ g = nativeLiftedMarkedBoothAction85 psi)
    (span : ∀ X Z, DirectSum.IsInternal (P.G.space k X Z))
    (tri : actualThreeArrowLawOfPhysicalStrictTable85 P.B Y.B (actualUnliftEveryNativeStrictMap85 g) span) :
    (actualKellerOriginalActionWithInitialDisplay85 a).post
      (actualOldNativeKellerMapOnChosenSourceRawDisplay85 g span tri) = psi := by
  obtain ⟨hp,hs⟩ := nativeKellerRegularLiftReadsOriginalPointAndAllChains85 a psi g fac
  apply actualKellerOneObjectActionsAgreeOnAllHomogeneous85 _ _ hp
  intro n x
  exact (heq_of_eq (actualChosenKellerMapComputesEveryOriginalCoefficient85 g span tri a n x)).trans
    (actualRawValuesOfNativeLiftedComponentHEq85 (Y:=Y) hp (hs n x))

#print axioms actualKellerOneObjectActionsAgreeOnAllHomogeneous85
#print axioms actualOriginalKellerRegularSquareOnOldAction85
end HigherReconstruction.PeifferBar.Adjoined
end
