import HigherReconstruction.DiagonalSection31DROriginalPolyPointTerm31

/-! The unchanged actual degree-zero polyvector curvature is equivalent
to the original source MC equation on exactly the same element. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct

variable {k : Type} [Field k]

private theorem polyPoint_tmul_unit_eq_zero31 {V : Type}
    [AddCommGroup V] [Module k V] (t : V) :
    t ⊗ₜ[k] (1 : Forms k 0) = 0 ↔ t = 0 := by
  constructor
  · intro ht
    let U : V ⊗[k] Forms k 0 →ₗ[k] V :=
      (TensorProduct.rid k V).toLinearMap.comp
        ((point k).toLinearEquiv.toLinearMap.lTensor V)
    calc
      t = U (t ⊗ₜ[k] (1 : Forms k 0)) := by
        symm
        change TensorProduct.rid k V
          ((point k).toLinearEquiv.toLinearMap.lTensor V (t ⊗ₜ[k] (1 : Forms k 0))) = t
        rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        change (point k) (1 : Forms k 0) • t = t
        rw [map_one, one_smul]
      _ = 0 := by rw [ht, map_zero]
  · rintro rfl
    exact TensorProduct.zero_tmul _ _

variable {I : Type} [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyPoint_curvature_iff31 (o : Weight.Labels I) (W : ℕ)
    (x : Weight.Pos k I W 1) :
    (polyOps k o W).MC ((polyOps k o W).pointEquiv.symm (srcUnit x)) ↔
      Weight.Point o W x.val := by
  let A := polyOps k o W
  let X : A.Zero 0 := A.pointEquiv.symm (srcUnit x)
  change A.MC X ↔ Weight.Point o W x.val
  have hH : A.horizontal X 0 = 0 := nativePolyPoint_horizontalZero31 o W X
  let c (m : ℕ) : Weight.Trunc k I W 2 m :=
    (2:k)⁻¹ • Weight.Shell.b o (Weight.window k I W 1 m x) (Weight.window k I W 1 m x)
  let C : A.One 0 0 := (2:k)⁻¹ • A.term X 0 0
  have hc : A.MC X ↔ C = 0 := by
    rw [A.point_iff X, hH, zero_add]
  have law : Weight.Point o W x.val ↔ ∀ m, c m = 0 := Weight.Shell.vertex_iff o x
  have read (m : ℕ) : C.val m = c m ⊗ₜ[k] (1 : Forms k 0) := by
    change (2:k)⁻¹ • (A.term X 0 0).val m = _
    rw [show (A.term X 0 0).val m = _ from nativePolyPoint_termAt31 o W x m,
      TensorProduct.smul_tmul']
  have det (m : ℕ) : c m ⊗ₜ[k] (1 : Forms k 0) = 0 ↔ c m = 0 :=
    polyPoint_tmul_unit_eq_zero31 (k:=k) (V:=Weight.Trunc k I W 2 m) (c m)
  refine hc.trans ((?_ : C = 0 ↔ ∀ m, c m = 0).trans law.symm)
  constructor
  · intro h m
    have z : C.val m = 0 :=
      congrArg (fun y : A.One 0 0 => y.val m) h
    exact (det m).mp ((read m).symm.trans z)
  · intro h
    apply Subtype.ext
    funext m
    change C.val m = 0
    exact (read m).trans ((det m).mpr (h m))

#print axioms nativePolyPoint_curvature_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
