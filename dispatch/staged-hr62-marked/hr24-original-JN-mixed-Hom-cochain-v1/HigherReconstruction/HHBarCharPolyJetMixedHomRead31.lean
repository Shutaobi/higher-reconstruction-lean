import HigherReconstruction.HHBarCharPolyJetRightNatural31

/-! The original ordered mixed Hom as native full graded right-natural
families. The range has that precise membership, not an assumed representability. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (i j : Bool) (N : ℕ) (n : ℤ)

def literalPolyJetMove31 {p q : ℤ} (e : p = q) :
    M.literalPolyJetHomTerm31 S h i j N p ≃ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 S h i j N q := by
  subst q
  exact LinearEquiv.refl _ _

def literalPolyJetMixedToFamily31 :
    M.literalPolyJetHomTerm31 S h i j N n →ₗ[RelativeJetRing k N]
      M.literalPolyJetYonedaFamily31 S h i j N n where
  toFun x a p := M.literalPolyJetPMul31 S h a i j N (rfl : n + p = n + p) x
  map_add' x y := by
    funext a p
    exact map_add (M.literalPolyJetPMul31 S h a i j N (rfl : n + p = n + p)) x y
  map_smul' c x := by
    funext a p
    exact map_smul (M.literalPolyJetPMul31 S h a i j N (rfl : n + p = n + p)) c x

private theorem mixed_toFamily_reindex31 (m : ℤ) (e : n = m)
    (x : M.literalPolyJetHomTerm31 S h i j N n) (a : Bool) (p : ℤ) :
    M.literalPolyJetPMul31 S h a i j N (show m + p = n + p by rw [← e])
        (M.literalPolyJetMove31 S h i j N e x) =
      M.literalPolyJetMixedToFamily31 S h i j N n x a p := by
  subst m
  rfl

theorem literalPolyJetMixedToFamily_as_leftMul31 (x : M.literalPolyJetHomTerm31 S h i j N n) :
    M.literalPolyJetMixedToFamily31 S h i j N n x =
      M.literalPolyJetLeftMulFamily31 S h i j N n
        (M.literalPolyJetMove31 S h i j N (add_zero n).symm x) := by
  funext a p
  exact (mixed_toFamily_reindex31 M S h i j N n (n + 0) (add_zero n).symm x a p).symm

private theorem rightNatural_implies_unit31 (F : M.literalPolyJetYonedaFamily31 S h i j N n)
    (f : M.literalPolyJetRightNatural31 S h i j N n F) :
    M.literalPolyJetUnitEqualized31 S h i j N n F := by
  intro a p z
  have step (m : ℤ) (e : 0 + p = m) :
      F a m (M.literalPolyJetPMul31 S h a i i N e (M.literalPolyJetUnit31 S h i N) z) =
        M.literalPolyJetPMul31 S h a i j N (show (n + 0) + p = n + m by omega)
          (F i 0 (M.literalPolyJetUnit31 S h i N)) z := by
    subst m
    exact f a i 0 p (M.literalPolyJetUnit31 S h i N) z
  exact step p (zero_add p)

def literalPolyJetRightNaturalSub31 :
    Submodule (RelativeJetRing k N) (M.literalPolyJetYonedaFamily31 S h i j N n) :=
  LinearMap.range (M.literalPolyJetMixedToFamily31 S h i j N n)

theorem literalPolyJetRightNaturalSub_mem31 (F : M.literalPolyJetYonedaFamily31 S h i j N n) :
    F ∈ M.literalPolyJetRightNaturalSub31 S h i j N n ↔
      M.literalPolyJetRightNatural31 S h i j N n F := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [M.literalPolyJetMixedToFamily_as_leftMul31]
    exact M.literalPolyJetLeftMul_rightNatural31 S h i j N n _
  · intro hF
    let z := F i 0 (M.literalPolyJetUnit31 S h i N)
    let e := M.literalPolyJetMove31 S h i j N (add_zero n).symm
    have F_eq : F = M.literalPolyJetLeftMulFamily31 S h i j N n z :=
      (M.literalPolyJetUnitEqualized_iff31 S h i j N n F).mp
        (rightNatural_implies_unit31 M S h i j N n F hF)
    refine ⟨e.symm z, ?_⟩
    rw [M.literalPolyJetMixedToFamily_as_leftMul31]
    change M.literalPolyJetLeftMulFamily31 S h i j N n (e (e.symm z)) = F
    rw [e.apply_symm_apply]
    exact F_eq.symm

theorem literalPolyJetMixedToFamily_injective31 :
    Function.Injective (M.literalPolyJetMixedToFamily31 S h i j N n) := by
  intro x y he
  have hval := congrArg (fun F : M.literalPolyJetYonedaFamily31 S h i j N n =>
    F i 0 (M.literalPolyJetUnit31 S h i N)) he
  simp only [M.literalPolyJetMixedToFamily_as_leftMul31, M.literalPolyJetLeftMul_at_unit31] at hval
  exact (M.literalPolyJetMove31 S h i j N (add_zero n).symm).injective hval

def literalPolyJetMixedReadEquiv31 :
    M.literalPolyJetHomTerm31 S h i j N n ≃ₗ[RelativeJetRing k N]
      ↥(M.literalPolyJetRightNaturalSub31 S h i j N n) :=
  LinearEquiv.ofInjective (M.literalPolyJetMixedToFamily31 S h i j N n)
    (M.literalPolyJetMixedToFamily_injective31 S h i j N n)

theorem literalPolyJetMixedRead_apply31 (x : M.literalPolyJetHomTerm31 S h i j N n)
    (a : Bool) (p : ℤ) :
    (M.literalPolyJetMixedReadEquiv31 S h i j N n x).val a p =
      M.literalPolyJetPMul31 S h a i j N (rfl : n + p = n + p) x := rfl

theorem literalPolyJetMixedRead_twoRestrictions31 (x : M.literalPolyJetHomTerm31 S h i j N n)
    (p : ℤ) :
    (M.literalPolyJetMixedReadEquiv31 S h i j N n x).val false p =
      M.literalPolyJetPMul31 S h false i j N (rfl : n + p = n + p) x ∧
    (M.literalPolyJetMixedReadEquiv31 S h i j N n x).val true p =
      M.literalPolyJetPMul31 S h true i j N (rfl : n + p = n + p) x :=
  ⟨M.literalPolyJetMixedRead_apply31 S h i j N n x false p,
    M.literalPolyJetMixedRead_apply31 S h i j N n x true p⟩

#print axioms literalPolyJetRightNaturalSub_mem31
#print axioms literalPolyJetMixedReadEquiv31
#print axioms literalPolyJetMixedRead_twoRestrictions31
end HigherReconstruction.Characteristic.K.Axis.Omission
