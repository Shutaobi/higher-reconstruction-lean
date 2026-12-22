import HigherReconstruction.DiagonalSection31DROriginalHochEvenPointAt31

/-! The very same installed even Hochschild Ω₀ point satisfies curvature
if and only if the original completed Hochschild vertex does. All
quotient cuts, the differential, and the bilateral bracket are unchanged. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativeHochEvenPoint_curvature_iff31 (P : Palette k I) (W : ℕ)
    (x : Pos P .even (W:ℤ) 1) :
    (hochOps P W).MC ((hochOps P W).pointEquiv.symm (tgtUnit x)) ↔
      MC P .even (W:ℤ) x.val := by
  let A := hochOps P W
  let X : A.Zero 0 := A.pointEquiv.symm (tgtUnit x)
  let C : A.One 0 0 := A.horizontal X 0 + (2:k)⁻¹ • A.term X 0 0
  let v (m : ℕ) := IntervalQuotient.cut P .even (W:ℤ) 1 m x
  have hd (m : ℕ) :
      (A.horizontal X 0).val m =
        IntervalQuotient.d P .even (W:ℤ) 1 m (v m) ⊗ₜ[k] (1 : Forms k 0) :=
    nativeHochEvenPoint_horizontalAt31 P W x m
  have hb (m : ℕ) :
      (A.term X 0 0).val m =
        IntervalQuotient.b P .even (W:ℤ) 1 1 m (v m) (v m) ⊗ₜ[k] (1 : Forms k 0) :=
    nativeHochEvenPoint_termAt31 P W x m
  have read (m : ℕ) :
      C.val m = IntervalQuotient.curv (v m) ⊗ₜ[k] (1 : Forms k 0) := by
    change (A.horizontal X 0).val m + (2:k)⁻¹ • (A.term X 0 0).val m = _
    rw [hd m, hb m, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    rfl
  have detect (m : ℕ) (z : Trunc P .even (W:ℤ) 2 m) :
      z ⊗ₜ[k] (1 : Forms k 0) = 0 ↔ z = 0 := by
    let V := Trunc P .even (W:ℤ) 2 m
    let p : V ⊗[k] Forms k 0 →ₗ[k] V :=
      (TensorProduct.rid k V).toLinearMap.comp
        ((point k).toLinearEquiv.toLinearMap.lTensor V)
    have hp : p (z ⊗ₜ[k] (1 : Forms k 0)) = z := by
      change TensorProduct.rid k V
        ((point k).toLinearEquiv.toLinearMap.lTensor V (z ⊗ₜ[k] (1 : Forms k 0))) = z
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      change (point k) (1 : Forms k 0) • z = z
      rw [map_one, one_smul]
    constructor
    · intro h
      rw [h, map_zero] at hp
      exact hp.symm
    · rintro rfl
      exact TensorProduct.zero_tmul _ _
  change A.MC X ↔ MC P .even (W:ℤ) x.val
  rw [A.point_iff X, IntervalQuotient.vertex_iff x]
  change C = 0 ↔ ∀ m, IntervalQuotient.curv (v m) = 0
  constructor
  · intro h m
    have e := congrArg (fun y : A.One 0 0 => y.val m) h
    change C.val m = 0 at e
    rw [read m] at e
    exact (detect m _).mp e
  · intro h
    apply Subtype.ext
    funext m
    change C.val m = 0
    rw [read m]
    exact (detect m _).mpr (h m)

#print axioms nativeHochEvenPoint_curvature_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
