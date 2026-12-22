import HigherReconstruction.OddRoofTails

/-! The exact condition on each restriction F^s of the linear term,
including the image and kernel statements on all cycles. This is
stronger than a quasi-isomorphism of the unfiltered underlying complexes. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}

variable [CharZero k]

structure TailQuasi (j l : Side) (M s : ℤ) (R : Module.End k (Arrays P)) : Prop where
  preserves : ∀ {p f}, f ∈ tail P j M s p → R f ∈ tail P l M s p
  chain : ∀ (p : ℤ) (f : Arrays P), dAt P l p (R f) = R (dAt P j p f)
  surj : ∀ {p f}, f ∈ tail P l M s p → dAt P l p f = 0 →
    ∃ g ∈ tail P j M s p, dAt P j p g = 0 ∧
      ∃ h ∈ tail P l M s (p-1), dAt P l (p-1) h = f - R g
  inj : ∀ {p f t}, f ∈ tail P j M s p → dAt P j p f = 0 →
    t ∈ tail P l M s (p-1) → dAt P l (p-1) t = R f →
    ∃ h ∈ tail P j M s (p-1), dAt P j (p-1) h = f

theorem fixed_every_tail (M s : ℤ) : TailQuasi P .fixed .odd M s LinearMap.id where
  preserves := fun hf => tail_include P hf
  chain := fun _ _ => rfl
  surj := by
    intro p f hf hz
    obtain ⟨_,a,_,b⟩ := fixed_representative P hf.1 hz
    exact ⟨_,tail_avg P hf,a,_,tail_K P hf,b⟩
  inj := by
    intro p f t hf _ ht he
    exact ⟨_,tail_avg P ht,(fixed_primitive P hf.1 ht.1 he).2⟩

theorem literal_every_tail (M s : ℤ) : TailQuasi P .fixed .even M s (restrict P) where
  preserves := fun hf => tail_literal P hf
  chain := fun p f => (restrict_δ P p f).symm
  surj := by
    intro p f hf hz
    obtain ⟨_,h,e⟩ := lift_cycle P hf.1 hz
    exact ⟨_,tail_back P hf,h,0,Submodule.zero_mem _,by rw [map_zero,e,sub_self]⟩
  inj := by
    intro p f t hf hz ht he
    exact ⟨_,(tail P .fixed _ _ _).add_mem (tail_fixedH P hf) (tail_back P ht),
      (lift_primitive P hf.1 hz ht.1 he).2⟩

theorem projection_every_tail (M s : ℤ) : TailQuasi P .odd .even M s (restrict P) where
  preserves := by
    intro p f hf
    rw [← restrict_avg]
    exact tail_literal P (tail_avg P hf)
  chain := fun p f => (restrict_δ P p f).symm
  surj := by
    intro p f hf hz
    obtain ⟨_,h,e⟩ := lift_cycle P hf.1 hz
    exact ⟨_,tail_include P (tail_back P hf),h,0,Submodule.zero_mem _,by rw [map_zero,e,sub_self]⟩
  inj := by
    intro p f t hf hz ht he
    refine ⟨_,(tail P .odd _ _ _).add_mem (tail_totalH P hf)
      (tail_include P (tail_back P ht)),?_⟩
    change δ (d P) p f = 0 at hz
    change δ (dg₀ P) (p-1) t = restrict P f at he
    change δ (d P) (p-1) _ = _
    have h := total_homotopy P hf.1
    rw [hz,map_zero,add_zero] at h
    rw [map_add,h,back_chain P ht.1,sub_add_cancel,he,sub_add_cancel]

theorem even_slice_lift {g : Arrays P}
    (hf : f ∈ oddC P p) (hc : Slice P true n u e f) (hz : δ (d P) p f = 0)
    (ht : t ∈ evenC P (p-1)) (hs : Slice P false (n-1) u e t)
    (hg : g ∈ evenC P p) (hv : Slice P false n u e g)
    (he : δ (dg₀ P) (p-1) t = restrict P f - g) :
    back P p g ∈ oddC P p ∧ Slice P true n u e (back P p g) ∧
    ∃ h ∈ oddC P (p-1), Slice P true (n-1) u e h ∧
      δ (d P) (p-1) h = f - back P p g := by
  refine ⟨(back_mem P hg).1,slice_back P hv p,_,
    (oddC P _).add_mem (totalH_mem P hf) (back_mem P ht).1,
    slice_sum P (slice_totalH P hc p) (slice_back P hs _),?_⟩
  have h := total_homotopy P hf
  rw [hz,map_zero,add_zero] at h
  rw [map_add,h,back_chain P ht,sub_add_cancel,he,map_sub]
  abel

#print axioms fixed_every_tail
#print axioms literal_every_tail
#print axioms projection_every_tail
#print axioms even_slice_lift
end Prism
end Taylor
end HigherReconstruction.OddRoof
