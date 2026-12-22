import HigherReconstruction.DiagonalBRTVActualKoszulCone31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31

/-! Explicit direct-sum coordinates of the true native strict K cone.
The second summand changes index by +1 on the original A carrier. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} (f : A ⟶ B)

def foldKoszulConeOut31 : foldTotalCarrier31 (nativeKoszulCone31 f) →ₗ[P k I]
    (foldTotalCarrier31 B × foldTotalCarrier31 A) :=
  DirectSum.toModule (P k I) ℤ _ fun i =>
    ((foldTotalIn31 B i).comp (LinearMap.fst _ _ _)).prod
      ((foldTotalIn31 A (i+1)).comp (LinearMap.snd _ _ _))

theorem foldKoszulConeOut_on31 (i : ℤ) (x : (nativeKoszulCone31 f).base.cochain.X i) :
    foldKoszulConeOut31 f (foldTotalIn31 (nativeKoszulCone31 f) i x) =
      (foldTotalIn31 B i x.1,foldTotalIn31 A (i+1) x.2) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => (nativeKoszulCone31 f).base.cochain.X j)
    (φ:=fun j =>
      ((foldTotalIn31 B j).comp (LinearMap.fst _ _ _)).prod
        ((foldTotalIn31 A (j+1)).comp (LinearMap.snd _ _ _))) i x

def foldKoszulConeInB31 : foldTotalCarrier31 B →ₗ[P k I] foldTotalCarrier31 (nativeKoszulCone31 f) :=
  DirectSum.toModule (P k I) ℤ _ fun i =>
    (foldTotalIn31 (nativeKoszulCone31 f) i).comp (LinearMap.inl _ _ _)

theorem foldKoszulConeInB_on31 (i : ℤ) (x : B.base.cochain.X i) :
    foldKoszulConeInB31 f (foldTotalIn31 B i x) = foldTotalIn31 (nativeKoszulCone31 f) i (x,0) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => B.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 (nativeKoszulCone31 f) j).comp (LinearMap.inl _ _ _)) i x

theorem foldKoszulConeAIndex31 (i : ℤ) : i=(i-1)+1 := by omega

def foldKoszulConeInA31 : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 (nativeKoszulCone31 f) :=
  DirectSum.toModule (P k I) ℤ _ fun i => (foldTotalIn31 (nativeKoszulCone31 f) (i-1)).comp
    ((LinearMap.inr _ _ _).comp (castComponent A.base (foldKoszulConeAIndex31 i)))

theorem foldKoszulConeInA_on31 (i : ℤ) (x : A.base.cochain.X i) :
    foldKoszulConeInA31 f (foldTotalIn31 A i x) =
      foldTotalIn31 (nativeKoszulCone31 f) (i-1) (0,castComponent A.base (foldKoszulConeAIndex31 i) x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 (nativeKoszulCone31 f) (j-1)).comp
      ((LinearMap.inr _ _ _).comp (castComponent A.base (foldKoszulConeAIndex31 j)))) i x

def foldKoszulConeIn31 : (foldTotalCarrier31 B × foldTotalCarrier31 A) →ₗ[P k I]
    foldTotalCarrier31 (nativeKoszulCone31 f) :=
  (foldKoszulConeInB31 f).coprod (foldKoszulConeInA31 f)

theorem foldKoszulConeOut_inB31 (x : foldTotalCarrier31 B) :
    foldKoszulConeOut31 f (foldKoszulConeInB31 f x) = (x,0) := by
  have h : (foldKoszulConeOut31 f).comp (foldKoszulConeInB31 f) = LinearMap.inl _ _ _ := by
    apply DirectSum.linearMap_ext (P k I)
    intro i
    apply LinearMap.ext
    intro y
    change foldKoszulConeOut31 f (foldKoszulConeInB31 f (foldTotalIn31 B i y)) = (foldTotalIn31 B i y,0)
    rw [foldKoszulConeInB_on31,foldKoszulConeOut_on31,map_zero]
  exact LinearMap.congr_fun h x

theorem foldKoszulConeOut_inA31 (x : foldTotalCarrier31 A) :
    foldKoszulConeOut31 f (foldKoszulConeInA31 f x) = (0,x) := by
  have h : (foldKoszulConeOut31 f).comp (foldKoszulConeInA31 f) = LinearMap.inr _ _ _ := by
    apply DirectSum.linearMap_ext (P k I)
    intro i
    apply LinearMap.ext
    intro y
    change foldKoszulConeOut31 f (foldKoszulConeInA31 f (foldTotalIn31 A i y)) = (0,foldTotalIn31 A i y)
    rw [foldKoszulConeInA_on31,foldKoszulConeOut_on31]
    exact Prod.ext (map_zero _) (foldTotalIn_cast31 A (foldKoszulConeAIndex31 i) y)
  exact LinearMap.congr_fun h x

theorem foldKoszulConeOut_in31 (x : foldTotalCarrier31 B × foldTotalCarrier31 A) :
    foldKoszulConeOut31 f (foldKoszulConeIn31 f x) = x := by
  change foldKoszulConeOut31 f (foldKoszulConeInB31 f x.1 + foldKoszulConeInA31 f x.2) = x
  rw [map_add,foldKoszulConeOut_inB31,foldKoszulConeOut_inA31]
  exact Prod.ext (add_zero _) (zero_add _)

#print axioms foldKoszulConeOut_on31
#print axioms foldKoszulConeInB_on31
#print axioms foldKoszulConeInA_on31
#print axioms foldKoszulConeOut_in31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
