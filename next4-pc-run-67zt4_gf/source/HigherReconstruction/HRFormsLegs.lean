import HigherReconstruction.HRFormsActualOps
import HigherReconstruction.HRFormsMCModel

/- HRFormsMixedSym | source 3cb28eedbc1737b7bf38520ee4d4afa8ab4a66f224597b4b01f070a3038100cd
The actual quotient versions of DR.Vectors.op and IntervalQuotient.b satisfy the needed negative transpose law at positions (0,1) and (1,0). With the already chosen shifted signs, both orders agree. This is an ingredient for the interval equations, not by itself their equivalence. -/

/-! Both orders of the mixed pair in the Ω₁ curvature yield the same
coefficient in shifted convention. This is checked on the *quotient*
brackets, from the previously checked ambient skew formula. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
variable {k : Type} [Field k]
def Mixed (A : Ops k) : Prop :=
  ∀ m (x : (A.D 1).G m) (y : (A.D 0).G m),
    A.B (-1) 0 m y x = A.B 0 (-1) m x y
end HigherReconstruction.HRForms.Ops

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {W m : ℕ}
set_option maxHeartbeats 640000

theorem op_mixed (o : Weight.Labels I) (x : Weight.Trunc k I W 1 m)
    (y : Weight.Trunc k I W 0 m) :
    DR.Vectors.op o k W 0 1 m y x = - DR.Vectors.op o k W 1 0 m x y := by
  obtain ⟨u,rfl⟩ := Weight.window_onto (k:=k) (I:=I) (W:=W) (d:=1) (m:=m) x
  obtain ⟨v,rfl⟩ := Weight.window_onto (k:=k) (I:=I) (W:=W) (d:=0) (m:=m) y
  have h : Weight.Shell.B o k W 0 1 v u = -Weight.Shell.B o k W 1 0 u v :=
    Subtype.ext (Shift.Forms.source_skew o u.val v.val)
  rw [DR.Vectors.op_at,DR.Vectors.op_at,Weight.Shell.cut_b,Weight.Shell.cut_b,h]
  change Weight.window k I W 1 m (-Weight.Shell.B o k W 1 0 u v) =
    - Weight.window k I W 1 m (Weight.Shell.B o k W 1 0 u v)
  exact map_neg (Weight.window k I W 1 m) (Weight.Shell.B o k W 1 0 u v)

theorem norm_mixed (P : Palette k I) (x : Trunc P .even (W:ℤ) 1 m)
    (y : Trunc P .even (W:ℤ) 0 m) :
    IntervalQuotient.b P .even (W:ℤ) 0 1 m y x =
      -IntervalQuotient.b P .even (W:ℤ) 1 0 m x y := by
  obtain ⟨u,rfl⟩ := (layer P .even (W:ℤ) 1 m).mkQ_surjective x
  obtain ⟨v,rfl⟩ := (layer P .even (W:ℤ) 0 m).mkQ_surjective y
  have h : IntervalQuotient.B P .even (W:ℤ) 0 1 v u =
      -IntervalQuotient.B P .even (W:ℤ) 1 0 u v := by
    apply Subtype.ext
    rw [IntervalQuotient.B_val,Submodule.coe_neg,IntervalQuotient.B_val]
    exact Shift.Forms.target_skew P .even u.val v.val
  exact congrArg (IntervalQuotient.cut P .even (W:ℤ) 1 m) h

theorem shifted_mixed (V : Type) [AddCommGroup V] [Module k V] (x y : V) (h : y = -x) :
    Weight.χ k (-1) • y = Weight.χ k 0 • x := by
  rw [show Weight.χ k (-1) = -1 by norm_num [Weight.χ],
    show Weight.χ k 0 = 1 by simp [Weight.χ],neg_one_smul,one_smul,h,neg_neg]

theorem shifted_op (o : Weight.Labels I) (W : ℕ) : (polyOps k o W).Mixed := by
  intro m x y
  exact shifted_mixed (k:=k) (Weight.Trunc k I W 1 m) _ _ (op_mixed o x y)

theorem shifted_norm [CharZero k] (P : Palette k I) (W : ℕ) : (hochOps P W).Mixed := by
  intro m x y
  exact shifted_mixed (k:=k) (Trunc P .even (W:ℤ) 1 m) _ _ (norm_mixed P x y)

#print axioms op_mixed
#print axioms norm_mixed
#print axioms shifted_op
#print axioms shifted_norm
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/- HRFormsLegs | source 14c20aeb0da6c2975bd0301d8701e986e3b0fc3cf5811ddcab7e881ee673a7c2
Exact shifted operations on all three completed Hochschild array towers built from IntervalQuotient at every level. The even tower is definitionally the same as the one used by onForms, and mixed symmetry follows from actual skew on each side. -/

/-! The three original array filtrations. The even one reduces to the
previous target definition; the other two involve the actual fixed and
odd Hochschild cochains, not fresh chosen complexes. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
namespace Legs
variable {P : Palette k I} {M : ℤ} {j l : Side} {R : Module.End k (Arrays P)}
set_option maxHeartbeats 710000
set_option synthInstance.maxHeartbeats 120000

abbrev slices (P : Palette k I) (j : Side) (M d : ℤ) : Tower k where
  G m := Trunc P j M d m
  down _ _ h := Submodule.factor (layer_mono P (j:=j) (M:=M) (p:=d) h)

def ops (P : Palette k I) (j : Side) (M : ℤ) : Ops k where
  D := slices P j M
  δ p i := IntervalQuotient.d P j M (p+1) i
  lowerD := by
    intro p a b h x
    obtain ⟨u,rfl⟩ := (layer P j M (p+1) b).mkQ_surjective x
    rfl
  square := by
    intro p m x
    obtain ⟨u,rfl⟩ := (layer P j M (p+1) m).mkQ_surjective x
    have h : IntervalQuotient.D P j M (p+1+1) (IntervalQuotient.D P j M (p+1) u) = 0 :=
      Subtype.ext (tail_square P u.property)
    change IntervalQuotient.cut P j M (p+1+1+1) m
      (IntervalQuotient.D P j M (p+1+1) (IntervalQuotient.D P j M (p+1) u)) = 0
    rw [h,map_zero]
  B p q m := Weight.χ k p • IntervalQuotient.b P j M (p+1) (q+1) m
  lowerB := by
    intro p q a b h x y
    obtain ⟨u,rfl⟩ := (layer P j M (p+1) b).mkQ_surjective x
    obtain ⟨v,rfl⟩ := (layer P j M (q+1) b).mkQ_surjective y
    simp only [LinearMap.smul_apply,map_smul]
    rfl

theorem same_even (P : Palette k I) (W : ℕ) : ops P .even (W:ℤ) = hochOps P W := rfl

theorem mixed (P : Palette k I) (j : Side) (M : ℤ) : (ops P j M).Mixed := by
  intro m x y
  apply shifted_mixed (k:=k) (Trunc P j M 1 m)
    (IntervalQuotient.b P j M 1 0 m x y) (IntervalQuotient.b P j M 0 1 m y x)
  obtain ⟨u,rfl⟩ := (layer P j M 1 m).mkQ_surjective x
  obtain ⟨v,rfl⟩ := (layer P j M 0 m).mkQ_surjective y
  have h : IntervalQuotient.B P j M 0 1 v u = - IntervalQuotient.B P j M 1 0 u v := by
    apply Subtype.ext
    rw [IntervalQuotient.B_val,Submodule.coe_neg,IntervalQuotient.B_val]
    exact Shift.Forms.target_skew P j u.val v.val
  change IntervalQuotient.cut P j M 1 m (IntervalQuotient.B P j M 0 1 v u) =
    - IntervalQuotient.cut P j M 1 m (IntervalQuotient.B P j M 1 0 u v)
  rw [h,map_neg]

def dom (P : Palette k I) (j : Side) (M : ℤ) : SetData := locus (ops P j M)
theorem same_dom (P : Palette k I) (W : ℕ) : dom P .even (W:ℤ) = hochMC P W := rfl

#print axioms ops
#print axioms same_even
#print axioms mixed
#print axioms same_dom
end Legs
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
