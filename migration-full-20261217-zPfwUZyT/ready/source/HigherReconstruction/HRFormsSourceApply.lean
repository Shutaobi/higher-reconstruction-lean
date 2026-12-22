import HigherReconstruction.HRFormsPacking

/-! Evaluation of both components of source curvature on actual
single-support generators. The bracket is the positive polyvector
quotient's own Schouten operation, never an assumed MC predicate. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000
namespace Seed
variable (o : Weight.Labels I) (z y : Seed k I W n 0)

theorem horizontal_zero (x : (polyOps k o W).AtZero m n) (f : ℕ) :
    (polyOps k o W).horizontalCut m n f x = 0 := by
  change ((0 : Weight.Trunc k I W (-(f:ℤ)+1) m →ₗ[k]
    Weight.Trunc k I W (-(f:ℤ)+1+1) m).rTensor (Forms k n)) (x f) = 0
  rw [LinearMap.rTensor_zero,LinearMap.zero_apply]

theorem presentOne_hit (m : ℕ) (q : Seed k I W n 1) :
    presentOne o m q q.a = Weight.window k I W (-(q.a:ℤ)+1+1) m q.nextV ⊗ₜ[k] q.ω.val :=
  Pi.single_eq_same _ _

theorem presentOne_miss (m a : ℕ) (q : Seed k I W n 1) (h : a≠q.a) :
    presentOne o m q a = 0 := Pi.single_eq_of_ne h _

theorem unary_apply (m f : ℕ) :
    (polyOps k o W).linearCut m n f (present o m z) = presentOne o m z.step f := by
  rw [Ops.linearCut,LinearMap.add_apply,horizontal_zero,zero_add]
  cases f with
  | zero =>
    rw [Ops.verticalCut,LinearMap.zero_apply,presentOne_miss _ _ _ _ (by simp [step])]
  | succ a =>
    rw [Ops.verticalCut,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.smul_apply]
    by_cases e : a = z.a
    · subst a
      have hv : (polyOps k o W).coord m n z.a (present o m z) =
          Weight.window k I W (-(z.a:ℤ)+1) m z.rootV ⊗ₜ[k] z.ω.val :=
        (polyOps k o W).put_hit _
      rw [hv,LinearMap.lTensor_tmul,← TensorProduct.tmul_smul]
      have ht := presentOne_hit o m z.step
      rw [step_w] at ht
      exact (regrade_window o _ z.rootV z.step.nextV rfl
        (Weight.χ k (-(z.a:ℤ)) • HRForms.d k n z.ω.val)).trans ht.symm
    · have hv : (polyOps k o W).coord m n a (present o m z) = 0 :=
        (polyOps k o W).put_miss _ e
      rw [hv,map_zero,smul_zero,map_zero,presentOne_miss _ _ _ _ (by simp [step,e])]

def joinV : Weight.Pos k I W ((-(z.a:ℤ)+1)+(-(y.a:ℤ)+1)) :=
  Weight.χ k (-(z.a:ℤ)) • Weight.Shell.B o k W (-(z.a:ℤ)+1) (-(y.a:ℤ)+1) z.rootV y.rootV

theorem joinV_val : (joinV o z y).val = (z.join y o).nextV.val := by
  change Weight.χ k (-(z.a:ℤ)) •
      Weight.br o (-(z.a:ℤ)+1) (-(y.a:ℤ)+1) z.rootV.val y.rootV.val =
    Weight.χ k (0-(z.a:ℤ)) •
      Weight.br o (0-(z.a:ℤ)+1) (0-(y.a:ℤ)+1) z.rootV.val y.rootV.val
  rw [zero_sub,zero_sub]

theorem joined_cut (m : ℕ) :
    rawBinary n (-(y.a:ℤ)) z.a
      ((polyOps k o W).B (-(z.a:ℤ)) (-(y.a:ℤ)) m)
      (Weight.window k I W (-(z.a:ℤ)+1) m z.rootV ⊗ₜ[k] z.ω.val)
      (Weight.window k I W (-(y.a:ℤ)+1) m y.rootV ⊗ₜ[k] y.ω.val) =
    Weight.window k I W ((-(z.a:ℤ)+1)+(-(y.a:ℤ)+1)) m (joinV o z y) ⊗ₜ[k]
      (z.join y o).ω.val := by
  rw [rawBinary_pure,join_w,TensorProduct.tmul_smul,joinV,map_smul]
  apply congrArg
  apply congrArg (fun w => w ⊗ₜ[k] (z.ω.val * y.ω.val))
  exact congrArg (fun w : Weight.Trunc k I W ((-(z.a:ℤ)+1)+(-(y.a:ℤ)+1)) m =>
    Weight.χ k (-(z.a:ℤ)) • w) (Weight.Shell.cut_b (o:=o) z.rootV y.rootV m)

theorem binary_apply (m f : ℕ) :
    (polyOps k o W).quadraticCut m n f (present o m z) (present o m y) =
      presentOne o m (z.join y o) f := by
  by_cases h : z.a+y.a=f
  · subst f
    rw [present,present,Ops.quadratic_hit _ _ _ rfl,joined_cut]
    exact (regrade_window o _ (joinV o z y) (z.join y o).nextV
      (joinV_val o z y) (z.join y o).ω.val).trans (presentOne_hit o m (z.join y o)).symm
  · rw [present,present,Ops.quadratic_miss _ _ _ h]
    exact (presentOne_miss o m f (z.join y o) (Ne.symm h)).symm

#print axioms unary_apply
#print axioms joinV_val
#print axioms joined_cut
#print axioms binary_apply
end Seed
namespace Pieces
variable (o : Weight.Labels I) (x : (polyOps k o W).Zero n) {j b : ℕ}
variable (u : Fin j → ZeroSeed k I W n) (hu : Matches o x m b u)

include hu in
theorem source_matches (hf : f≤b) :
    (polyOps k o W).slice x m f = (∑ i, (u i).present o m) f := by
  rw [source_slice,hu f hf,Finset.sum_apply,Finset.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => (Seed.present_at o m f (u i)).symm

include hu in
theorem linear_matches (hf : f≤b) :
    unaryTerms (A:=polyOps k o W) x m f = ∑ i, Seed.presentOne o m (u i).step f := by
  let A := polyOps k o W
  have eq : A.linearCut m n f (A.slice x m) =
      A.linearCut m n f (∑ i, Seed.present o m (u i)) := by
    simp only [A,Ops.linearCut,LinearMap.add_apply,Seed.horizontal_zero,zero_add]
    cases f with
    | zero => rfl
    | succ d =>
      have he : A.coord m n d (A.slice x m) = A.coord m n d (∑ i, Seed.present o m (u i)) :=
        source_matches o x u hu (show d ≤ b by omega)
      rw [Ops.verticalCut,LinearMap.comp_apply,LinearMap.comp_apply,
        LinearMap.comp_apply,LinearMap.comp_apply,he]
  exact eq.trans (by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => Seed.unary_apply o (u i) m f)

include hu in
theorem quadratic_matches (hf : f≤b) :
    bracketTerms (A:=polyOps k o W) x m f =
      ∑ i, ∑ l, Seed.presentOne o m ((u i).join (u l) o) f := by
  let A := polyOps k o W
  let Y := ∑ i, Seed.present o m (u i)
  have eq : A.quadraticCut m n f (A.slice x m) (A.slice x m) = A.quadraticCut m n f Y Y := by
    simp only [Ops.quadraticCut,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : A.coord m n i.val (A.slice x m) = A.coord m n i.val Y :=
      source_matches o x u hu (show i.val ≤ b by omega)
    have g : A.coord m n (f-i.val) (A.slice x m) = A.coord m n (f-i.val) Y :=
      source_matches o x u hu (show f-i.val ≤ b by omega)
    simp only [Ops.pairCut,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,e,g]
  refine eq.trans ?_
  simp only [Y,map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    Seed.binary_apply o (u i) (u l) m f

#print axioms source_matches
#print axioms linear_matches
#print axioms quadratic_matches
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
