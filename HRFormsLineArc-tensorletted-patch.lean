import HigherReconstruction.HRFormsLineBinary
import HigherReconstruction.HRFormsLineCarrier
import HigherReconstruction.HRFormsLegs
import HigherReconstruction.HRFormsResidual
import HigherReconstruction.HRFormsMCModel

/- HRFormsLineSystem | source 46122b0601b99dc54eec5830faf199cee747d8f81655557fa0fd5166efabc331
Internal Ω₁ descent: for the actual shifted mixed bracket symmetry, the two signed exterior coefficients are the original curvature and evolution polynomials, and jointly detect completed MC at all levels. Endpoint and DR comparison not asserted here. -/

/-! Completed polynomial equation on Ω₁.
At every cut the two nonzero possible exterior coefficients are computed;
both directions of the MC equivalence use tensor injectivity and
compatibility of the *same* towers. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open OddRoof.CompletedInterval
open OddRoof.DiscChart.Weight
open Polynomial
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k]
set_option maxHeartbeats 620000

theorem half_pair {V : Type} [AddCommGroup V] [Module k V] (x : V) :
    (2:k)⁻¹ • (x + x) = x := by
  rw [← two_smul k x,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

variable (A : Ops k) (z : A.Wires)

def wireEven (m : ℕ) : (A.D 2).G m ⊗[k] Polynomial k :=
  let u : (A.D 2).G m ⊗[k] Polynomial k := (A.δ 0 m).rTensor (Polynomial k) (z.1.val m)
  let v : (A.D 2).G m ⊗[k] Polynomial k := bracket (A.B 0 0 m) (z.1.val m) (z.1.val m)
  u + (2:k)⁻¹ • v

def wireOdd (m : ℕ) : (A.D 1).G m ⊗[k] Polynomial k :=
  let u : (A.D 1).G m ⊗[k] Polynomial k := (A.δ (-1) m).rTensor (Polynomial k) (z.2.val m)
  let v : (A.D 1).G m ⊗[k] Polynomial k := bracket (A.B 0 (-1) m) (z.1.val m) (z.2.val m)
  derivative.lTensor ((A.D 1).G m) (z.1.val m) - (u + v)

theorem even_cut (m : ℕ) :
    (A.curv (A.line z) 0).val m =
      (Line.poly k).toLinearMap.lTensor ((A.D 2).G m) (A.wireEven z m) := by
  rw [curv,Fin.sum_univ_one,vertical,add_zero]
  let x := (Line.even k).toLinearMap.lTensor ((A.D 1).G m) (z.1.val m)
  let u : (A.D 2).G m ⊗[k] Forms k 1 :=
    (A.δ 0 m).rTensor (Forms k 1) ((piece k 1 0).subtype.lTensor ((A.D 1).G m) x)
  let v : (A.D 2).G m ⊗[k] Forms k 1 := binary 1 0 0 0 (A.B 0 0 m) x x
  change u + (2:k)⁻¹ • v = _
  dsimp only [x,u,v,wireEven]
  rw [map_add,map_smul]
  exact congrArg₂ (fun a b : (A.D 2).G m ⊗[k] Forms k 1 => a + (2:k)⁻¹ • b)
    (Line.unary_even (U:=(A.D 1).G m) (V:=(A.D 2).G m) (A.δ 0 m) (z.1.val m))
    (Line.pair_even (V:=(A.D 1).G m) (U:=(A.D 1).G m) (W:=(A.D 2).G m)
      (A.B 0 0 m) (z.1.val m) (z.1.val m))

theorem odd_cut (h : A.Mixed) (m : ℕ) :
    (A.curv (A.line z) 1).val m =
      (Line.differential k).lTensor ((A.D 1).G m) (A.wireOdd z m) := by
  rw [curv,Fin.sum_univ_two]
  let x := (Line.even k).toLinearMap.lTensor ((A.D 1).G m) (z.1.val m)
  let y := (Line.odd k).toLinearMap.lTensor ((A.D 0).G m) (z.2.val m)
  let u : (A.D 1).G m ⊗[k] Forms k 1 :=
    (A.δ (-1) m).rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor ((A.D 0).G m) y)
  let v : (A.D 1).G m ⊗[k] Forms k 1 :=
    (d k 1).lTensor ((A.D 1).G m) ((piece k 1 0).subtype.lTensor ((A.D 1).G m) x)
  let r : (A.D 1).G m ⊗[k] Forms k 1 := binary 1 (-1) 0 1 (A.B 0 (-1) m) x y
  let l : (A.D 1).G m ⊗[k] Forms k 1 := binary 1 0 1 0 (A.B (-1) 0 m) y x
  change u + χ k 0 • v + (2:k)⁻¹ • (r+l) = _
  dsimp only [x,y,u,v,r,l,wireOdd]
  have hu := Line.unary_odd (U:=(A.D 0).G m) (V:=(A.D 1).G m) (A.δ (-1) m) (z.2.val m)
  have hv := Line.vertical_even (V:=(A.D 1).G m) (z.1.val m)
  have hr := Line.pair_right (V:=(A.D 1).G m) (U:=(A.D 0).G m) (W:=(A.D 1).G m)
    (A.B 0 (-1) m) (z.1.val m) (z.2.val m)
  have hl := Line.pair_left (V:=(A.D 0).G m) (U:=(A.D 1).G m) (W:=(A.D 1).G m)
    (A.B (-1) 0 m) (z.2.val m) (z.1.val m)
  rw [show χ k 0 = 1 by simp [χ],one_smul]
  have hh := congrArg₂ (fun a b : (A.D 1).G m ⊗[k] Forms k 1 => a + b) hu hv
  have hp := congrArg₂ (fun a b : (A.D 1).G m ⊗[k] Forms k 1 => a + b) hr hl
  refine (congrArg₂ (fun a b : (A.D 1).G m ⊗[k] Forms k 1 => a + (2:k)⁻¹ • b) hh hp).trans ?_
  have swap0 (a : (A.D 1).G m ⊗[k] Polynomial k) (b : (A.D 0).G m ⊗[k] Polynomial k) :
      bracket (A.B (-1) 0 m) b a = bracket (A.B 0 (-1) m) a b := by
    induction a with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | tmul v p =>
      induction b with
      | zero => simp
      | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
      | tmul u t =>
        rw [bracket_pure,bracket_pure,mul_comm t p]
        exact congrArg (fun w : (A.D 1).G m => w ⊗ₜ[k] (p*t)) (h m v u)
  let x₀ := z.1.val m
  let y₀ := z.2.val m
  let out := (Line.differential k).lTensor ((A.D 1).G m)
  let p : (A.D 1).G m ⊗[k] Polynomial k := (A.δ (-1) m).rTensor (Polynomial k) y₀
  let q := derivative.lTensor ((A.D 1).G m) x₀
  let bR : (A.D 1).G m ⊗[k] Polynomial k := bracket (A.B 0 (-1) m) x₀ y₀
  let bL : (A.D 1).G m ⊗[k] Polynomial k := bracket (A.B (-1) 0 m) y₀ x₀
  have sw : bL = bR := swap0 x₀ y₀
  change out (-p) + out q + (2:k)⁻¹ • (out (-bR) + out (-bL)) =
      out (q - (p + bR))
  rw [sw,half_pair]
  simp only [map_sub,map_add,map_neg]
  abel

theorem wire_iff (h : A.Mixed) :
    A.MC (A.line z) ↔ ∀ m, A.wireEven z m = 0 ∧ A.wireOdd z m = 0 := by
  rw [A.line_iff]
  constructor
  · rintro ⟨a,b⟩ m
    constructor
    · apply Line.even_inj k ((A.D 2).G m)
      rw [← even_cut,a,map_zero]
      rfl
    · apply Line.odd_inj k ((A.D 1).G m)
      rw [← odd_cut A z h,b,map_zero]
      rfl
  intro t
  constructor
  · apply Subtype.ext; funext m
    rw [even_cut,(t m).1,map_zero]
    rfl
  · apply Subtype.ext; funext m
    rw [odd_cut A z h,(t m).2,map_zero]
    rfl

#print axioms even_cut
#print axioms odd_cut
#print axioms wire_iff
end HigherReconstruction.HRForms.Ops
end

/- HRFormsLineFace | source ade1ad1bc41375f4f355d2775991cdda390288fb00a3a2c75a16371b4c984537
Completed Ω₁ endpoints at the actual barycentric projections. The predicate fits uses precisely CompletedInterval.Equations simultaneously at every finite cut. Its equivalence with MC plus the oriented endpoints is internal; no simplicial inversion supplied. -/

/-! Compatibility of the actual barycentric faces with the interval
evaluation maps. The orientation is dictated by vertex 1 at t₀=0 and
vertex 0 at t₀=1. No auxiliary homotopy relation is introduced. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open OddRoof.CompletedInterval
open Polynomial
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k]
set_option maxHeartbeats 540000
variable (A : Ops k)

def coeffAt (a : A.Zero 0) (m : ℕ) : (A.D 1).G m :=
  TensorProduct.rid k ((A.D 1).G m) ((A.axis a).val m)

omit [CharZero k] in
theorem coeff_eq (a b : A.Zero 0) :
    a = b ↔ ∀ m, A.coeffAt a m = A.coeffAt b m := by
  constructor
  · rintro rfl m; rfl
  intro e
  apply A.axis.injective
  apply Subtype.ext
  funext m
  exact (TensorProduct.rid k ((A.D 1).G m)).injective (e m)

theorem face_tensor (u : Fin 2) (m : ℕ) (x : (A.D 1).G m ⊗[k] Polynomial k) :
    A.inputScalar m
      ((pullPiece k (n:=1) (m:=0) (fun _ => u) 0).lTensor ((A.D 1).G m)
        ((Line.even k).toLinearMap.lTensor ((A.D 1).G m) x)) =
    ev (if u=0 then (1:k) else 0) x := by
  induction x with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | tmul v p =>
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,inputScalar_at,ev_pure]
    change point k (pull k (fun _ : Fin 1 => u) (Line.poly k p)) • v = _
    rw [point_pull,Line.face]
    change (Line.read k (Line.poly k p)).fst.eval (if u=0 then (1:k) else 0) • v = _
    rw [Line.read_poly]
    rfl

theorem face_cut (u : Fin 2) (z : A.Wires) (m : ℕ) :
    A.coeffAt (A.restrict (l:=0) (fun _ => u) (A.line z)) m =
    ev (if u=0 then (1:k) else 0) (z.1.val m) := by
  rw [coeffAt,← axis_at]
  exact A.face_tensor u m (z.1.val m)

def fits (a b : A.Zero 0) (z : A.Wires) : Prop :=
  ∀ m, Equations (A.δ (-1) m) (A.δ 0 m) (A.B 0 (-1) m) (A.B 0 0 m)
    (A.coeffAt a m) (A.coeffAt b m) (z.1.val m) (z.2.val m)

theorem fits_iff (h : A.Mixed) (a b : A.Zero 0) (z : A.Wires) :
    A.fits a b z ↔ A.MC (A.line z) ∧
      A.restrict (l:=0) (fun _ => (1 : Fin 2)) (A.line z) = a ∧
      A.restrict (l:=0) (fun _ => (0 : Fin 2)) (A.line z) = b := by
  rw [wire_iff A z h,A.coeff_eq _ a,A.coeff_eq _ b]
  simp only [face_cut,show (1:Fin 2) ≠ 0 from by decide,if_false,if_true]
  constructor
  · intro e
    exact ⟨fun m => ⟨(e m).curvature,sub_eq_zero.mpr (e m).evolution⟩,
      fun m => (e m).start,fun m => (e m).finish⟩
  rintro ⟨t,h₀,h₁⟩ m
  exact ⟨h₀ m,h₁ m,(t m).1,sub_eq_zero.mp (t m).2⟩

#print axioms coeff_eq
#print axioms face_cut
#print axioms fits_iff
end HigherReconstruction.HRForms.Ops
end

/- HRFormsLineArc | source 8d2ba90873d2918a3ec9690392359f68239b3df224bf85a9240f5089f3a93cf6
Identification of the actual arc subtype of locus A with the completed interval equations, under the precise mixed symmetry. No inverse on classes or chosen paths as input. -/

/-! The two face conditions use vertex 1 for start, vertex 0 for finish,
as in the pre-existing simplicial recognition statement. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W : ℕ} {o : Weight.Labels I}
set_option maxHeartbeats 710000
set_option synthInstance.maxHeartbeats 120000

def arcSeries (A : Ops k) (h : A.Mixed) (a b : (locus A).obj 0) :
    {z : A.Wires // A.fits a.val b.val z} ≃ (locus A).Arc a b where
  toFun z := by
    have c := (A.fits_iff h a.val b.val z.val).mp z.property
    exact ⟨⟨A.line z.val,c.1⟩,Subtype.ext c.2.1,Subtype.ext c.2.2⟩
  invFun y := by
    refine ⟨A.line.symm y.val.val,(A.fits_iff h a.val b.val _).mpr ?_⟩
    rw [A.line.apply_symm_apply]
    exact ⟨y.val.property,congrArg Subtype.val y.property.1,congrArg Subtype.val y.property.2⟩
  left_inv z := Subtype.ext (A.line.symm_apply_apply z.val)
  right_inv y := Subtype.ext (Subtype.ext (A.line.apply_symm_apply y.val.val))

#print axioms arcSeries

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
