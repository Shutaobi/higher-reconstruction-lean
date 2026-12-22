import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceSparseBoundary31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceCappedRoof31
import HigherReconstruction.DiagonalBRTVNativeQAcSourceRoof31

/-! Actual qAc vanishing from the same original Coker to a genuinely
positively shifted coordinate stalk. Refine each given source quasi
roof by the literal finite Coker cap, then use its actual native
one-row boundary. This is not a statement about qPerf fullness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)
variable {J : Type u}

private theorem actualLiteralFreeSourceLength_exists31 (l : ℤ) (j : ℕ) :
    ∃ n : ℕ, j+1 < n ∧ -(n : ℤ) < l := by
  refine ⟨j+2+(-l).toNat, by omega, ?_⟩
  by_cases h : l ≤ 0
  · have h' : ((-l).toNat : ℤ) = -l := Int.toNat_of_nonneg (by omega)
    omega
  · omega

include a in
theorem actualLiteralQAcCoker_toShiftedCoordinateStalk_zero31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R) (hF : F ≠ 0)
    (j : ℕ) (P₀ : Coh R) (coord : P₀.M ≃ₗ[R] (J → R))
    (x : (qAc R).obj (object (actualLiteralConnectingCokerAt31 s Q initial 0)) ⟶
      (qAc R).obj (nativeShift31 (object P₀) ((j : ℤ)+1))) :
    x = (qAc R).map (actualNativeConePredZeroChain31
      (object (actualLiteralConnectingCokerAt31 s Q initial 0)) (nativeShift31 (object P₀) ((j : ℤ)+1))) := by
  let M := object (actualLiteralConnectingCokerAt31 s Q initial 0)
  let Y := nativeShift31 (object P₀) ((j : ℤ)+1)
  obtain ⟨U,p,g,hp,hg⟩ := actualNativeQAc_every_arrow_has_sourceRoof31 x
  obtain ⟨n,hn,hnU⟩ := actualLiteralFreeSourceLength_exists31 U.lower j
  obtain ⟨l,_,hl⟩ := actualLiteralFreeSourceCappedRoof31 s Q a initial n hLift hnU p hp
  let A := actualLiteralFreeSourceCapped31 s Q a initial n
  let p' : A ⟶ M := l ≫ p
  let g' : A ⟶ Y := l ≫ g
  have hp' : (quasiIso R) p' := by
    change (quasiIso R) (l ≫ p)
    rw [hl]
    exact actualLiteralFreeSourceCappedAug_quasi31 s Q a initial n
  have hread : (qAc R).map p' ≫ x = (qAc R).map g' := by
    change (qAc R).map (l ≫ p) ≫ x = (qAc R).map (l ≫ g)
    rw [CategoryTheory.Functor.map_comp (qAc R) l p, CategoryTheory.Functor.map_comp (qAc R) l g,
      CategoryTheory.Category.assoc, hg]
  have hb := actualLiteralFreeSourceCappedSparseBoundary31 s Q a initial n hF j hn P₀ coord g'
  have hbi : ActualNativeSparseChainRowBoundary31 g' (-((j : ℤ)+1)) := by
    have hi : Int.negSucc j = -((j : ℤ)+1) := by omega
    rw [← hi]
    exact hb
  exact actualNativeQAcShiftedStalk_zero_of_sourceRowBoundary31 P₀ ((j : ℤ)+1) p' hp' g' x hread hbi

include a in
theorem actualLiteralQAcCoker_toShiftedCoordinateStalk_subsingleton31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R) (hF : F ≠ 0)
    (j : ℕ) (P₀ : Coh R) (coord : P₀.M ≃ₗ[R] (J → R)) :
    Subsingleton ((qAc R).obj (object (actualLiteralConnectingCokerAt31 s Q initial 0)) ⟶
      (qAc R).obj (nativeShift31 (object P₀) ((j : ℤ)+1))) :=
  ⟨fun x y => (actualLiteralQAcCoker_toShiftedCoordinateStalk_zero31 s Q a initial hLift hF j P₀ coord x).trans
     (actualLiteralQAcCoker_toShiftedCoordinateStalk_zero31 s Q a initial hLift hF j P₀ coord y).symm⟩

#print axioms actualLiteralQAcCoker_toShiftedCoordinateStalk_zero31
#print axioms actualLiteralQAcCoker_toShiftedCoordinateStalk_subsingleton31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
