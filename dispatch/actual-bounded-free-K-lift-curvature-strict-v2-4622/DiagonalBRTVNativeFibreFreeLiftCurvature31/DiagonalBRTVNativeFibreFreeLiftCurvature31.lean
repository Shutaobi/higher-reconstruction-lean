import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftD31

/-! Divide the actual lifted curvature by the same F inside the
original coefficient ring. The quotient is a linear map, obtained by
one more actual finite-projective lift. Its coherence follows by
cancelling F on the identical finite free P term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A)
set_option maxRecDepth 4300

abbrev nativeFreeLiftMulF31 (F : P k I) (i : ℤ) :
    Module.End (P k I) (nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i) := F • LinearMap.id

private def nativeFreeLiftMulFRange31 (F : P k I) (i : ℤ) :
    nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i →ₗ[P k I]
      LinearMap.range (nativeFreeLiftMulF31 e F i) :=
  (nativeFreeLiftMulF31 e F i).codRestrict _ (fun x => ⟨x,rfl⟩)

omit [Algebra k R] in
private theorem nativeFreeLiftMulFRange_surj31 (F : P k I) (i : ℤ) :
    Function.Surjective (nativeFreeLiftMulFRange31 e F i) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,Subtype.ext hx⟩

private def nativeFreeLiftCurvatureToRange31 (i : ℤ) :
    nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i →ₗ[P k I]
      LinearMap.range (nativeFreeLiftMulF31 e F ((i+1)+1)) :=
  ((nativeFreeLiftD31 s e (i+1)).comp (nativeFreeLiftD31 s e i)).codRestrict _ (fun x =>
    (nativeFibreFreeCoordsPi_eqZero31 s _).1 (nativeFreeLiftD_sq_pi_zero31 s e i x))

private theorem nativeFreeLiftT_exists31 (i : ℤ) :
    ∃ T : nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i →ₗ[P k I]
        nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e ((i+1)+1),
      (nativeFreeLiftMulFRange31 e F ((i+1)+1)).comp T = nativeFreeLiftCurvatureToRange31 s e i := by
  letI : Module.Projective (P k I) (nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i) :=
    inferInstanceAs (Module.Projective (P k I) (Fin (e i).rank → P k I))
  exact Module.projective_lifting_property (nativeFreeLiftMulFRange31 e F ((i+1)+1))
    (nativeFreeLiftCurvatureToRange31 s e i) (nativeFreeLiftMulFRange_surj31 e F ((i+1)+1))

def nativeFreeLiftT31 (i : ℤ) :
    nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i →ₗ[P k I]
      nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e ((i+1)+1) :=
  Classical.choose (nativeFreeLiftT_exists31 s e i)

theorem nativeFreeLiftT_smul31 (i : ℤ) (x : nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i) :
    F • nativeFreeLiftT31 s e i x = nativeFreeLiftD31 s e (i+1) (nativeFreeLiftD31 s e i x) :=
  congrArg Subtype.val (LinearMap.congr_fun (Classical.choose_spec (nativeFreeLiftT_exists31 s e i)) x)

omit [Algebra k R] in
theorem nativeFreeLiftMulF_inj31 [IsDomain (P k I)] (hF : F ≠ 0) (i : ℤ) :
    Function.Injective (nativeFreeLiftMulF31 e F i) := by
  intro x y h
  funext j
  have hh : F * x j = F * y j := congrFun h j
  exact mul_left_cancel₀ hF hh

theorem nativeFreeLiftDT31 [IsDomain (P k I)] (hF : F ≠ 0) (i : ℤ)
    (x : nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i) :
    nativeFreeLiftD31 s e ((i+1)+1) (nativeFreeLiftT31 s e i x) =
      nativeFreeLiftT31 s e (i+1) (nativeFreeLiftD31 s e i x) := by
  apply nativeFreeLiftMulF_inj31 e hF (((i+1)+1)+1)
  change F • nativeFreeLiftD31 s e ((i+1)+1) (nativeFreeLiftT31 s e i x) =
    F • nativeFreeLiftT31 s e (i+1) (nativeFreeLiftD31 s e i x)
  rw [← map_smul,nativeFreeLiftT_smul31,nativeFreeLiftT_smul31]

#print axioms nativeFreeLiftT31
#print axioms nativeFreeLiftT_smul31
#print axioms nativeFreeLiftDT31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
