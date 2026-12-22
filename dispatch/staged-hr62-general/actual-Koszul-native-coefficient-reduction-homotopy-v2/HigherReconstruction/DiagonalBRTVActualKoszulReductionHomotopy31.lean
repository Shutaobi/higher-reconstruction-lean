import HigherReconstruction.DiagonalBRTVActualKoszulReductionFactor31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionNeg31
import HigherReconstruction.DiagonalBRTVNativeHomotopyIffDelta31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31

/-! Genuine strict K homotopies into the restriction of an actual
R-complex descend to the genuine native bounded R homotopy. The
same quotient representative and the same signed δ are used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
open BoundedCoh.NativeHomotopy (NativeHomotopic)
open BoundedCoh.NativeMinus (nativeHomotopy_iff_delta31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : KoszulBounded31 F} {B : BoundedCoh R}

theorem nativeKoszulReductionFactor_homotopic31 (f g : A ⟶ nativeKoszulObj31 s B)
    (h : nativeKoszulHomotopyRel31 F f g) :
    NativeHomotopic (A:=nativeKoszulReductionBoundedR31 s A) (B:=B)
      (nativeKoszulReductionFactor31 s f) (nativeKoszulReductionFactor31 s g) := by
  obtain ⟨η,hD,hH⟩ := h
  let C := nativeKoszulReductionBoundedR31 s A
  let τ : Homogeneous C B (-1) := nativeKoszulReductionFactorNeg31 s η hH
  let ξ : Homogeneous (restrictNativeBounded31 s C) (restrictNativeBounded31 s B) (-1) :=
    restrictNativeHomogeneous31 s τ
  refine (nativeHomotopy_iff_delta31 _ _).mpr ⟨τ,?_⟩
  funext i
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := nativeKoszulReductionProjectionP_surj31 A i z
  let y : C.cochain.X i := (nativeKoszulReductionProjectionP31 A).app i x
  let yP : (restrictNativeBounded31 s C).cochain.X i := y
  have hτ : delta (-1) τ i y = delta (-1) ξ i yP :=
    LinearMap.congr_fun (congrFun (restrictNativeHomogeneous_delta31 s (-1) τ) i) yP
  have hy₀ : ξ i yP = η i x := nativeKoszulReductionFactorNeg_read31 s η hH i x
  have hy₁ : ξ (i+1) ((restrictNativeBounded31 s C).cochain.d i yP) =
      η (i+1) (A.base.cochain.d i x) := by
    change ξ (i+1) ((nativeKoszulReductionP31 A).d i ((nativeKoszulReductionProjectionP31 A).app i x)) =
      η (i+1) (A.base.cochain.d i x)
    rw [(nativeKoszulReductionProjectionP31 A).comm i x]
    exact nativeKoszulReductionFactorNeg_read31 s η hH (i+1) (A.base.cochain.d i x)
  have hξη : delta (-1) ξ i yP = delta (-1) η i x := by
    rw [delta_eval,delta_eval,hy₀,hy₁]
    rfl
  exact hτ.trans (hξη.trans (hD i x))

#print axioms nativeKoszulReductionFactor_homotopic31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
