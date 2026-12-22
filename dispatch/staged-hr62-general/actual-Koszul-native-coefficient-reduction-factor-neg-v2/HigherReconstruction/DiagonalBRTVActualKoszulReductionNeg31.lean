import HigherReconstruction.DiagonalBRTVActualKoszulReductionR31
import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31

/-! A negative K-linear map to the actual R-restriction kills the
same two reduction relations, even before imposing its δ equation.
Hence the literal original negative map descends, not just its class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : KoszulBounded31 F} {B : BoundedCoh R}
variable (η : Homogeneous A.base (restrictNativeBounded31 s B) (-1))
variable (hH : ∀ i (x : A.base.cochain.X i),
  η (target i (-1)) (A.action.h i x) =
    -((nativeKoszulObj31 s B).action.h (target i (-1)) (η i x)))

include hH in
theorem nativeKoszulReductionNeg_kills31 (i : ℤ) :
    nativeKoszulReductionRel31 A i ≤ LinearMap.ker (η i) := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  change η i (F • x + actualKoszulHPrev31 A i y) = 0
  let e : target (i+1) (-1)=i := preDegree i (-1)
  have hη : η i (actualKoszulHPrev31 A i y) = 0 := by
    change η i (castComponent A.base e (A.action.h (i+1) y)) = 0
    have hw : η (target (i+1) (-1)) (A.action.h (i+1) y) = 0 := by
      have h := hH (i+1) y
      change η (target (i+1) (-1)) (A.action.h (i+1) y) = -(0 :
        (restrictNativeBounded31 s B).cochain.X (target (target (i+1) (-1)) (-1))) at h
      simpa only [neg_zero] using h
    rw [homogeneous_cast,hw,map_zero]
  rw [map_add,map_smul,restrictNativeF_acts_zero31,hη,add_zero]

def nativeKoszulReductionFactorNeg31 :
    Homogeneous (nativeKoszulReductionBoundedR31 s A) B (-1) :=
  fun i => by
    letI : Module (P k I) (B.cochain.X (target i (-1))) := Module.compHom _ s.π.toRingHom
    exact nativeFibreAnnihilatedOut31 s (N:=B.cochain.X (target i (-1)))
      (nativeKoszulReductionP_Fzero31 A i)
      ((nativeKoszulReductionRel31 A i).liftQ (η i) (nativeKoszulReductionNeg_kills31 s η hH i))

theorem nativeKoszulReductionFactorNeg_read31 (i : ℤ) (x : A.base.cochain.X i) :
    nativeKoszulReductionFactorNeg31 s η hH i ((nativeKoszulReductionProjectionP31 A).app i x) =
      η i x := rfl

#print axioms nativeKoszulReductionNeg_kills31
#print axioms nativeKoszulReductionFactorNeg_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
