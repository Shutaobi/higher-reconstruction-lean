import HigherReconstruction.PaperJoins.Sec031ActualAllDimTaylorScalarPointAction
import HigherReconstruction.HRFormsActualPair

/-! Recognize actual all-dimensional MC simplicial vertices using the
original two scalar MC loci. The point maps are equivalences, and the
actual nonlinear mcMap has exactly the already selected Series.star
as its degree-zero vertex map. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W : ℕ} (o : Weight.Labels I)

omit [CharZero k] in
private theorem scalarUnitTensorZero31 {V : Type} [AddCommGroup V] [Module k V] (v : V) :
    v ⊗ₜ[k] (1 : Forms k 0) = 0 ↔ v = 0 := by
  constructor
  · intro h
    have e := congrArg ((HRForms.point k).toLinearEquiv.toLinearMap.lTensor V) h
    simp only [LinearMap.lTensor_tmul,LinearEquiv.coe_coe,map_zero] at e
    have e' := congrArg (TensorProduct.rid k V) e
    simp only [TensorProduct.rid_tmul,map_zero] at e'
    change (HRForms.point k (1 : Forms k 0)) • v = 0 at e'
    simpa only [map_one,one_smul] using e'
  · rintro rfl
    rw [TensorProduct.zero_tmul]

omit [CharZero k] in
private theorem sourceScalarHorizontal31 (x : Weight.Pos k I W 1) (m : ℕ) :
    ((polyOps k o W).horizontal (nativeSourceScalarZero31 o x) 0).val m = 0 := by
  rw [Ops.horizontal,Chain.horizontal_at]
  change (0 : Weight.Trunc k I W 1 m →ₗ[k] Weight.Trunc k I W 2 m).rTensor (Forms k 0) _ = 0
  simp

set_option maxHeartbeats 600000 in
omit [CharZero k] in
private theorem sourceScalarTerm31 (x : Weight.Pos k I W 1) (m : ℕ) :
    ((polyOps k o W).term (nativeSourceScalarZero31 o x) 0 0).val m =
      Weight.Shell.b o (Weight.window k I W 1 m x) (Weight.window k I W 1 m x) ⊗ₜ[k]
        (1 : Forms k 0) := by
  change ((polyPair (k:=k) (o:=o) (W:=W) (p:=0) (q:=0)).value 0 0 0
    (srcUnit x) (srcUnit x)).val m = _
  simpa [unitForm,Weight.χ,Weight.Shell.cut_b] using
    (poly_cut_pure (k:=k) (o:=o) W 0 0 x x (unitForm k 0) (unitForm k 0) m)

private theorem targetScalarHorizontal31 (x : Pos P .even (W:ℤ) 1) (m : ℕ) :
    ((hochOps P W).horizontal (nativeTargetScalarZero31 P W x) 0).val m =
      IntervalQuotient.d P .even (W:ℤ) 1 m (IntervalQuotient.cut P .even (W:ℤ) 1 m x) ⊗ₜ[k]
        (1 : Forms k 0) := by
  rw [Ops.horizontal,Chain.horizontal_at,Ops.read,changeForm_at]
  change (IntervalQuotient.d P .even (W:ℤ) 1 m).rTensor (Forms k 0)
    ((piece k 0 0).subtype.lTensor (Trunc P .even (W:ℤ) 1 m)
      (IntervalQuotient.cut P .even (W:ℤ) 1 m x ⊗ₜ[k] unitForm k 0)) = _
  rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]; rfl

private theorem targetScalarTerm31 (x : Pos P .even (W:ℤ) 1) (m : ℕ) :
    ((hochOps P W).term (nativeTargetScalarZero31 P W x) 0 0).val m =
      IntervalQuotient.b P .even (W:ℤ) 1 1 m
        (IntervalQuotient.cut P .even (W:ℤ) 1 m x)
        (IntervalQuotient.cut P .even (W:ℤ) 1 m x) ⊗ₜ[k] (1 : Forms k 0) := by
  change ((normalizedPair (P:=P) (W:=W) (p:=0) (q:=0)).value 0 0 0
    (tgtUnit x) (tgtUnit x)).val m = _
  simpa [unitForm,Weight.χ,IntervalQuotient.cut_b] using
    (normalized_cut_pure (P:=P) W 0 0 x x (unitForm k 0) (unitForm k 0) m)

set_option maxHeartbeats 1200000 in
theorem nativeSourceScalarMC31 (x : Weight.Pos k I W 1) :
    Weight.Point o W x.val ↔ (polyOps k o W).MC (nativeSourceScalarZero31 o x) := by
  rw [Weight.Shell.vertex_iff,Ops.point_iff]
  let A := polyOps k o W
  let z := nativeSourceScalarZero31 o x
  have e (m : ℕ) : (A.horizontal z 0 + (2:k)⁻¹ • A.term z 0 0).val m =
      ((2:k)⁻¹ • Weight.Shell.b o (Weight.window k I W 1 m x)
        (Weight.window k I W 1 m x)) ⊗ₜ[k] (1 : Forms k 0) := by
    change (A.horizontal z 0).val m + (2:k)⁻¹ • (A.term z 0 0).val m = _
    rw [sourceScalarHorizontal31,sourceScalarTerm31,zero_add,TensorProduct.smul_tmul']
  constructor
  · intro h
    apply Subtype.ext
    funext m
    rw [e,h m,TensorProduct.zero_tmul]; rfl
  · intro h m
    have ht : ((2:k)⁻¹ • Weight.Shell.b o (Weight.window k I W 1 m x)
        (Weight.window k I W 1 m x)) ⊗ₜ[k] (1 : Forms k 0) = 0 := by
      rw [← e m,h]
      rfl
    have hh := congrArg ((HRForms.point k).toLinearEquiv.toLinearMap.lTensor
      (Weight.Trunc k I W (1+1) m)) ht
    simp only [LinearMap.lTensor_tmul,LinearEquiv.coe_coe,map_zero] at hh
    let L := (TensorProduct.rid k (Weight.Trunc k I W (1+1) m)).toLinearMap
    have he := congrArg L hh
    rw [L.map_zero] at he
    change (TensorProduct.rid k (Weight.Trunc k I W (1+1) m))
      (((2:k)⁻¹ • Weight.Shell.b o (Weight.window k I W 1 m x)
        (Weight.window k I W 1 m x)) ⊗ₜ[k] HRForms.point k (1 : Forms k 0)) = 0 at he
    rw [TensorProduct.rid_tmul] at he
    change (HRForms.point k (1 : Forms k 0)) •
      ((2:k)⁻¹ • Weight.Shell.b o (Weight.window k I W 1 m x) (Weight.window k I W 1 m x)) = 0 at he
    simpa only [map_one,one_smul] using he

set_option maxHeartbeats 1200000 in
theorem nativeTargetScalarMC31 (x : Pos P .even (W:ℤ) 1) :
    MC P .even (W:ℤ) x.val ↔ (hochOps P W).MC (nativeTargetScalarZero31 P W x) := by
  rw [IntervalQuotient.vertex_iff,Ops.point_iff]
  let A := hochOps P W
  let z := nativeTargetScalarZero31 P W x
  have e (m : ℕ) : (A.horizontal z 0 + (2:k)⁻¹ • A.term z 0 0).val m =
      IntervalQuotient.curv (IntervalQuotient.cut P .even (W:ℤ) 1 m x) ⊗ₜ[k] (1 : Forms k 0) := by
    change (A.horizontal z 0).val m + (2:k)⁻¹ • (A.term z 0 0).val m = _
    rw [targetScalarHorizontal31,targetScalarTerm31,IntervalQuotient.curv,
      TensorProduct.add_tmul,TensorProduct.smul_tmul']
  constructor
  · intro h
    apply Subtype.ext
    funext m
    rw [e,h m,TensorProduct.zero_tmul]; rfl
  · intro h m
    have ht : IntervalQuotient.curv (IntervalQuotient.cut P .even (W:ℤ) 1 m x) ⊗ₜ[k]
        (1 : Forms k 0) = 0 := by
      rw [← e m,h]
      rfl
    exact (scalarUnitTensorZero31 (k:=k) _).mp ht

def nativeSourceScalarEquiv31 : Weight.Pos k I W 1 ≃ (polyOps k o W).Zero 0 :=
  ((DR.Vectors.chart k I W).trans (srcAxis k I W).symm).trans (polyOps k o W).pointEquiv.symm

def nativeTargetScalarEquiv31 (P : Palette k I) (W : ℕ) :
    Pos P .even (W:ℤ) 1 ≃ (hochOps P W).Zero 0 :=
  ((DR.Hochschild.chart P .even (W:ℤ)).trans (tgtAxis P W).symm).trans
    (hochOps P W).pointEquiv.symm

omit [CharZero k] in
theorem nativeSourceScalarEquiv_at31 (x : Weight.Pos k I W 1) :
    nativeSourceScalarEquiv31 o x = nativeSourceScalarZero31 o x := by
  change (polyOps k o W).pointEquiv.symm ((srcAxis k I W).symm (DR.Vectors.chart k I W x)) = _
  rw [← srcUnit_chart x,Equiv.symm_apply_apply]; rfl

theorem nativeTargetScalarEquiv_at31 (x : Pos P .even (W:ℤ) 1) :
    nativeTargetScalarEquiv31 P W x = nativeTargetScalarZero31 P W x := by
  change (hochOps P W).pointEquiv.symm ((tgtAxis P W).symm (DR.Hochschild.chart P .even (W:ℤ) x)) = _
  rw [← tgtUnit_chart x,Equiv.symm_apply_apply]; rfl

def nativeSourcePoints31 : Left o W k ≃ (polyMC k o W).obj 0 :=
  let e : Left o W k ≃ {x : Weight.Pos k I W 1 // Weight.Point o W x.val} :=
    ⟨fun x => ⟨DR.Vectors.initial x,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  e.trans ((nativeSourceScalarEquiv31 o).subtypeEquiv (fun x => by
    rw [nativeSourceScalarEquiv_at31]; exact nativeSourceScalarMC31 o x))

def nativeTargetPoints31 (P : Palette k I) (W : ℕ) :
    DR.Vert P .even (W:ℤ) ≃ (hochMC P W).obj 0 :=
  let e : DR.Vert P .even (W:ℤ) ≃ {x : Pos P .even (W:ℤ) 1 // MC P .even (W:ℤ) x.val} :=
    ⟨fun x => ⟨DR.Hochschild.initial x,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  e.trans ((nativeTargetScalarEquiv31 P W).subtypeEquiv (fun x => by
    rw [nativeTargetScalarEquiv_at31]; exact nativeTargetScalarMC31 x))

theorem nativeNonlinearVertexMap31 (T : Series P W) (hs : Swap T) (hc : Core T o)
    (x : Left o W k) :
    (nativeTargetPoints31 P W) (DR.push T hs hc x) =
      (mcMap o T hs hc).app 0 ((nativeSourcePoints31 o) x) := by
  apply Subtype.ext
  change nativeTargetScalarEquiv31 P W (DR.Hochschild.initial (DR.push T hs hc x)) =
    onForms o T (nativeSourceScalarEquiv31 o (DR.Vectors.initial x))
  rw [nativeTargetScalarEquiv_at31,nativeSourceScalarEquiv_at31]
  exact (nativeOnFormsScalarZero31 o T (DR.Vectors.initial x)).symm

#print axioms nativeSourceScalarMC31
#print axioms nativeTargetScalarMC31
#print axioms nativeSourcePoints31
#print axioms nativeTargetPoints31
#print axioms nativeNonlinearVertexMap31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
