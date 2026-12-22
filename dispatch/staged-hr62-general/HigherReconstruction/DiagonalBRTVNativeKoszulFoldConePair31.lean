import HigherReconstruction.DiagonalBRTVNativeKoszulConeObj31

/-! The original native cone's Fold carrier is exactly the sum of the
two original Fold carriers, with the source component shifted by one.
Both directions are constructed using the actual degree inclusions. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable (f : A ⟶ B)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def coneFoldToPair31 :
    foldTotalCarrier31 (koszulNativeConeObj31 f) →ₗ[P k I]
      (foldTotalCarrier31 B × foldTotalCarrier31 A) :=
  DirectSum.toModule (P k I) ℤ _ fun i =>
    ((foldTotalIn31 B i).comp (LinearMap.fst _ _ _)).prod
      ((foldTotalIn31 A (i+1)).comp (LinearMap.snd _ _ _))

theorem coneFoldToPair_on31 (i : ℤ) (z : (koszulNativeConeObj31 f).base.cochain.X i) :
    coneFoldToPair31 f (foldTotalIn31 (koszulNativeConeObj31 f) i z) =
      (foldTotalIn31 B i z.1,foldTotalIn31 A (i+1) z.2) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => (koszulNativeConeObj31 f).base.cochain.X j)
    (φ:=fun j => ((foldTotalIn31 B j).comp (LinearMap.fst _ _ _)).prod
      ((foldTotalIn31 A (j+1)).comp (LinearMap.snd _ _ _))) i z

def coneFoldLeft31 : foldTotalCarrier31 B →ₗ[P k I] foldTotalCarrier31 (koszulNativeConeObj31 f) :=
  DirectSum.toModule (P k I) ℤ _ fun i =>
    (foldTotalIn31 (koszulNativeConeObj31 f) i).comp (LinearMap.id.prod 0)

theorem coneFoldLeft_on31 (i : ℤ) (x : B.base.cochain.X i) :
    coneFoldLeft31 f (foldTotalIn31 B i x) = foldTotalIn31 (koszulNativeConeObj31 f) i (x,0) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => B.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 (koszulNativeConeObj31 f) j).comp (LinearMap.id.prod 0)) i x

def coneFoldRightPiece31 (i : ℤ) :
    A.base.cochain.X i →ₗ[P k I] foldTotalCarrier31 (koszulNativeConeObj31 f) :=
  (foldTotalIn31 (koszulNativeConeObj31 f) (i-1)).comp
    ((0 : A.base.cochain.X ((i-1)+1) →ₗ[P k I] B.base.cochain.X (i-1)).prod LinearMap.id) |>.comp
      (castComponent A.base (show i=(i-1)+1 by omega))

def coneFoldRight31 : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 (koszulNativeConeObj31 f) :=
  DirectSum.toModule (P k I) ℤ _ (coneFoldRightPiece31 f)

theorem coneFoldRight_on31 (i : ℤ) (x : A.base.cochain.X i) :
    coneFoldRight31 f (foldTotalIn31 A i x) =
      foldTotalIn31 (koszulNativeConeObj31 f) (i-1) (0,castComponent A.base (show i=(i-1)+1 by omega) x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j) (φ:=coneFoldRightPiece31 f) i x

theorem coneFoldRight_succ31 (i : ℤ) (x : A.base.cochain.X (i+1)) :
    coneFoldRight31 f (foldTotalIn31 A (i+1) x) =
      foldTotalIn31 (koszulNativeConeObj31 f) i (0,x) := by
  simpa only [add_sub_cancel_right] using coneFoldRight_on31 f (i+1) x

def coneFoldFromPair31 :
    (foldTotalCarrier31 B × foldTotalCarrier31 A) →ₗ[P k I]
      foldTotalCarrier31 (koszulNativeConeObj31 f) :=
  (coneFoldLeft31 f).comp (LinearMap.fst _ _ _) + (coneFoldRight31 f).comp (LinearMap.snd _ _ _)

theorem coneFoldFromPair_to31 :
    (coneFoldFromPair31 f).comp (coneFoldToPair31 f) = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro z
  change coneFoldFromPair31 f (coneFoldToPair31 f (foldTotalIn31 (koszulNativeConeObj31 f) i z)) =
    foldTotalIn31 (koszulNativeConeObj31 f) i z
  rw [coneFoldToPair_on31]
  change coneFoldLeft31 f (foldTotalIn31 B i z.1) + coneFoldRight31 f (foldTotalIn31 A (i+1) z.2) =
    foldTotalIn31 (koszulNativeConeObj31 f) i z
  rw [coneFoldLeft_on31,coneFoldRight_succ31,← map_add]
  exact congrArg (foldTotalIn31 (koszulNativeConeObj31 f) i) (Prod.ext (add_zero _) (zero_add _))

theorem coneFoldToPair_from31 :
    (coneFoldToPair31 f).comp (coneFoldFromPair31 f) = LinearMap.id := by
  have hB : (coneFoldToPair31 f).comp (coneFoldLeft31 f) = LinearMap.id.prod 0 := by
    apply DirectSum.linearMap_ext (P k I)
    intro i
    apply LinearMap.ext
    intro x
    change coneFoldToPair31 f (coneFoldLeft31 f (foldTotalIn31 B i x)) = (foldTotalIn31 B i x,0)
    rw [coneFoldLeft_on31,coneFoldToPair_on31,map_zero]
  have hA : (coneFoldToPair31 f).comp (coneFoldRight31 f) = (0 : _ →ₗ[P k I] foldTotalCarrier31 B).prod LinearMap.id := by
    apply DirectSum.linearMap_ext (P k I)
    intro i
    apply LinearMap.ext
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i=j+1 := ⟨i-1,by omega⟩
    intro x
    change coneFoldToPair31 f (coneFoldRight31 f (foldTotalIn31 A (j+1) x)) = (0,foldTotalIn31 A (j+1) x)
    rw [coneFoldRight_succ31,coneFoldToPair_on31,map_zero]
  apply LinearMap.ext
  rintro ⟨u,v⟩
  change coneFoldToPair31 f (coneFoldLeft31 f u + coneFoldRight31 f v) = (u,v)
  rw [map_add]
  exact (congrArg₂ (·+·) (LinearMap.congr_fun hB u) (LinearMap.congr_fun hA v)).trans
    (Prod.ext (add_zero _) (zero_add _))

def coneFoldPairIso31 : foldTotalCarrier31 (koszulNativeConeObj31 f) ≃ₗ[P k I]
    (foldTotalCarrier31 B × foldTotalCarrier31 A) where
  toFun := coneFoldToPair31 f
  invFun := coneFoldFromPair31 f
  left_inv z := LinearMap.congr_fun (coneFoldFromPair_to31 f) z
  right_inv z := LinearMap.congr_fun (coneFoldToPair_from31 f) z
  map_add' := (coneFoldToPair31 f).map_add
  map_smul' := (coneFoldToPair31 f).map_smul

#print axioms coneFoldToPair_on31
#print axioms coneFoldRight_succ31
#print axioms coneFoldFromPair_to31
#print axioms coneFoldToPair_from31
#print axioms coneFoldPairIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
