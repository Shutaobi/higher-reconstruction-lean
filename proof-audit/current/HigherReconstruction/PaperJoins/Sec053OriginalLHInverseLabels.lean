import HigherReconstruction.PaperJoins.Sec053OriginalLHBinaryPhysicalDefect
import HigherReconstruction.PaperJoins.Sec053OriginalLHOddUnaryPhysicalMark

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
open PeifferLinear PeifferBridge

universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)

private theorem coefficientRead_aug53 (z : W.Q) :
    W.words.fragment.q (originalEvenRead53 W z) = aug W z := by
  have maps : W.words.fragment.q.comp (originalEvenRead53 W) = aug W := by
    apply W.hom_ext
    · intro x
      change W.words.fragment.q (originalEvenRead53 W (W.i x)) = aug W (W.i x)
      exact (congrArg (fun y : Λ => W.words.fragment.q y)
        (W.eval_i (AlgHom.id k Λ) 0 (mul_zero _) (zero_mul _) x)).trans (aug_coeff W x).symm
    · change W.words.fragment.q (originalEvenRead53 W W.hc) = aug W W.hc
      have hh : originalEvenRead53 W W.hc = 0 :=
        W.eval_hc (AlgHom.id k Λ) 0 (mul_zero _) (zero_mul _)
      rw [hh, map_zero, aug_h]
  exact DFunLike.congr_fun maps z

variable [Nontrivial W.words.fragment.H0] (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- The actual even F-one section, evaluated in the coefficient algebra. -/
def originalLHSigma53 : W.words.fragment.H0 →ₗ[k] Λ :=
  (originalEvenRead53 W).toLinearMap.comp
    ((At.cycles (full W).W (full W).d 0).subtype.comp
      ((F.up.s 0).comp (fullH0 W).symm.toLinearMap))

theorem originalLHSigma_quotient53 (x : W.words.fragment.H0) :
    W.words.fragment.q (originalLHSigma53 W F x) = x := by
  let h := (fullH0 W).symm x
  let c := F.up.s 0 h
  exact (coefficientRead_aug53 W c.val).trans ((fullH0_mk W c).symm.trans
    ((congrArg (fun y : COS.H (full W) 0 => fullH0 W y) (F.up.mark 0 h)).trans
      ((fullH0 W).apply_symm_apply x)))

theorem originalLHSigma_row53 (x : W.words.fragment.H0) :
    originalLHSigma53 W F x = originalEvenRead53 W ((basis W).ev
      (unary F.up.f (F.frame.mark.symm (DFinsupp.single 0 ((fullH0 W).symm x))))) :=
  (congrArg (fun z : W.Q => originalEvenRead53 W z)
    (fibreUpSectionValue51 F 0 ((fullH0 W).symm x))).symm

private theorem actualUnitLabel53 :
    F.frame.mark.symm (DFinsupp.single 0 ((fullH0 W).symm 1)) =
      Finsupp.single F.frame.unit (1 : k) := by
  let X := originalPeifferLive51 W
  let h : COS.H (full W) 0 :=
    (At.boundaries (full W).W (full W).d 0).mkQ (Anchor.Local.idCycle X)
  have read : fullH0 W h = 1 :=
    (fullH0_mk W (Anchor.Local.idCycle X)).trans (map_one (aug W))
  have eh : (fullH0 W).symm 1 = h := by
    apply (fullH0 W).injective
    exact ((fullH0 W).apply_symm_apply _).trans read.symm
  apply F.frame.mark.injective
  rw [LinearEquiv.apply_symm_apply, eh]
  exact F.down.unit_class.symm

theorem originalLHSigma_one53 : originalLHSigma53 W F 1 = 1 := by
  rw [originalLHSigma_row53, actualUnitLabel53, unary_single, F.up.strict.unit]
  change originalEvenRead53 W ((originalPeifferCoordinates51 W).r
    (Finsupp.single (originalPeifferCoordinates51 W).u 1)) = 1
  rw [(originalPeifferCoordinates51 W).actual_unit, map_one]

variable {N C : Type u} [AddCommGroup N] [Module k N] [CommRing C] [Module C N]
  {s : (balanced W).Choice} {a : FixedPhi.Actions k C W.words.fragment.H0 N}
  (p : Coefficients (balanced W) s a)

theorem originalLHOddCoefficientLabel53 (b : N) :
    W.words.π (W.out1 ((basis W).ev (unary F.up.f (F.frame.mark.symm
      (DFinsupp.single (-1) (fullHminus W (p.e.symm b))))))) = TwoTerm.ι p b :=
  originalLHOddUnaryPhysicalMark53 W F (p.e.symm b)

#print axioms originalLHSigma_quotient53
#print axioms originalLHSigma_row53
#print axioms originalLHSigma_one53
#print axioms originalLHOddCoefficientLabel53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end
