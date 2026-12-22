import HigherReconstruction.D5GeoGradedMultiply
import HigherReconstruction.PeifferMinusIsomorphism

/-! Read H⁻¹ on a cycle ∑ a h b of the original algebra, through the
balanced-kernel isomorphism. The extra basis chosen for the full
presentation disappears on each homogeneous representative. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 7600

def negative : LinearMap.ker (balanced W).bd ≃ₗ[k] H (full W) (-1) :=
  ((beta W).trans (COS.identify (presentation W) (-1))).trans
    (LinearEquiv.ofBijective (((basis W).strict (augmentation W)).onH (-1))
      ((basis W).qi (augmentation W) (-1)))

def word (z : W.words.fragment.Z) : Cy (full W) (-1) :=
  ⟨W.in1 z.val,W.mem_in1 _,(W.d_in1 z.val).trans
    ((congrArg W.i (show W.words.d₁ z.val = 0 from z.property)).trans (map_zero _))⟩

def coeff (x : Λ) : Cy (full W) 0 := ⟨W.i x,W.i_mem x,W.d_i x⟩

omit [Nontrivial W.words.fragment.H0] in
theorem coeff_mk (a : Λ) :
    fullH0 W (cls (full W) 0 (coeff W a)) = W.words.fragment.q a :=
  (fullH0_mk W (coeff W a)).trans (aug_coeff W a)

theorem negative_mk (z : W.words.fragment.Z) :
    negative W (W.words.fragment.projectCycles z) = cls (full W) (-1) (word W z) := by
  change negative W (W.words.fragment.identify (W.words.fragment.classOf z)) = _
  rw [negative,LinearEquiv.trans_apply,LinearEquiv.trans_apply,beta_mk,COS.identify_mk]
  rfl

omit [Nontrivial W.words.fragment.H0] in
theorem representatives : Function.Surjective W.words.fragment.projectCycles := by
  intro y
  obtain ⟨v,hv⟩ := W.words.fragment.identify.surjective y
  obtain ⟨z,hz⟩ := W.words.fragment.class_surjective v
  exact ⟨z,(congrArg W.words.fragment.identify hz).trans hv⟩

def rightZ (a : Λ) (z : W.words.fragment.Z) : W.words.fragment.Z :=
  ⟨W.words.fragment.act.R a z.val,by
    rw [LinearMap.mem_ker,W.words.fragment.right₁,LinearMap.mem_ker.mp z.property,zero_mul]⟩

omit [Nontrivial W.words.fragment.H0] in
theorem left_words (a : Λ) (z : W.words.fragment.Z) :
    word W (leftZ W a z) = product (coeff W a) (word W z) rfl :=
  Subtype.ext (W.in1_l a z.val)

omit [Nontrivial W.words.fragment.H0] in
theorem right_words (a : Λ) (z : W.words.fragment.Z) :
    word W (rightZ W a z) = product (word W z) (coeff W a) rfl :=
  Subtype.ext (W.in1_r a z.val)

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry
