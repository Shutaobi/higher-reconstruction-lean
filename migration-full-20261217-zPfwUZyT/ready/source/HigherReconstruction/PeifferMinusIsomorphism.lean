import HigherReconstruction.PeifferMinusCycles

/-! # The first negative layer of the full bar presentation is the balanced kernel
Boundary reflection uses actual length-two h-words. The left coefficient
action is computed on representatives, not imposed on the comparison.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

set_option maxHeartbeats 800000

theorem descend_bijective : Function.Bijective (descendMinus W) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := W.words.fragment.class_surjective x
    rw [descendMinus_mk,HHSemi.cls_zero] at hx
    obtain ⟨v,hv,e⟩ := hx
    rw [pW] at hv
    obtain ⟨w,hw⟩ := W.onto2 ⟨v,hv⟩
    change W.in2 w = v at hw
    rw [← hw,pD] at e
    have eq : W.in1 (W.words.d₂ w) = W.in1 z.val := (W.d_in2 w).symm.trans e
    have ez : W.words.d₂ w = z.val :=
      (W.out1_in1 _).symm.trans ((congrArg W.out1 eq).trans (W.out1_in1 _))
    exact (W.words.fragment.class_zero z).mpr ⟨w,Subtype.ext ez⟩
  · intro v
    obtain ⟨x,rfl⟩ := HHSemi.cls_surjective (presentation W) (-1) v
    obtain ⟨z,rfl⟩ := rawOnto W x
    exact ⟨_,descendMinus_mk W z⟩

def beta : LinearMap.ker (balanced W).bd ≃ₗ[k] HHSemi.Cohom (presentation W) (-1) :=
  W.words.fragment.identify.symm.trans
    (LinearEquiv.ofBijective _ (descend_bijective W))

theorem beta_mk (z : W.words.fragment.Z) :
    beta W (W.words.fragment.identify (W.words.fragment.classOf z)) =
      HHSemi.cls (presentation W) (-1) (raw W z) := by
  exact congrArg (descendMinus W) (W.words.fragment.identify.symm_apply_apply
    (W.words.fragment.classOf z))

def leftZ (a : Λ) (z : W.words.fragment.Z) : W.words.fragment.Z :=
  ⟨W.words.fragment.act.L a z.val, by
    rw [LinearMap.mem_ker,W.words.fragment.left₁,LinearMap.mem_ker.mp z.property,mul_zero]⟩

def rep0 (a : Λ) : (presentation W).weight 0 :=
  ⟨W.i a, by rw [pW]; exact W.i_mem a⟩

theorem raw_left (a : Λ) (z : W.words.fragment.Z) :
    raw W (leftZ W a z) = HHSemi.leftCycle (presentation W) (-1) (rep0 W a) (raw W z) :=
  Subtype.ext (W.in1_l a z.val)

theorem beta_left_mk (h : HHSemi.Presents (presentation W)) (s : (balanced W).Choice)
    (a : W.words.fragment.H0) (z : W.words.fragment.Z) :
    letI := h.leftModule (-1)
    beta W ((Kernel.actions s).left a (W.words.fragment.projectCycles z)) =
      a • beta W (W.words.fragment.projectCycles z) := by
  letI := h.leftModule (-1)
  have eq : (presentation W).π (rep0 W (s.σ a)).val = a :=
    (aug_coeff W _).trans (s.lift a)
  have act := h.action (-1) (rep0 W (s.σ a)) (raw W z)
  have ea : HHSemi.cls (presentation W) (-1) (raw W (leftZ W (s.σ a) z)) =
      a • HHSemi.cls (presentation W) (-1) (raw W z) :=
    (congrArg (HHSemi.cls (presentation W) (-1)) (raw_left W _ z)).trans
      (act.symm.trans (congrArg (fun t => t • HHSemi.cls (presentation W) (-1) (raw W z)) eq))
  exact (beta_mk W (leftZ W (s.σ a) z)).trans (ea.trans
    (congrArg (fun z => a • z) (beta_mk W z).symm))

theorem beta_left (h : HHSemi.Presents (presentation W)) (s : (balanced W).Choice)
    (a : W.words.fragment.H0) (x : LinearMap.ker (balanced W).bd) :
    letI := h.leftModule (-1)
    beta W ((Kernel.actions s).left a x) = a • beta W x := by
  letI := h.leftModule (-1)
  have onto : Function.Surjective (W.words.fragment.projectCycles) := by
    intro y
    obtain ⟨v,hv⟩ := W.words.fragment.identify.surjective y
    obtain ⟨z,hz⟩ := W.words.fragment.class_surjective v
    exact ⟨z,(congrArg W.words.fragment.identify hz).trans hv⟩
  obtain ⟨z,hz⟩ := onto x
  subst x
  exact beta_left_mk W h s a z

#print axioms beta
#print axioms beta_left
end HigherReconstruction.PeifferBar.Adjoined

