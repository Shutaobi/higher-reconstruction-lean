import HigherReconstruction.HHBCAnchor
/-! For two marked minimal endpoints, the actual bar inverse is strict.
It is not used to invert either individual transfer on the dg algebra. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarNormalizedDefect HHBarMap
open scoped TensorProduct
universe u
variable {k A C : Type u} [Field k] {a : A} {c : C}
  (f : List A → Letters k C) (e : Letters k A ≃ₗ[k] Letters k C)
  (he : unary f = e.toLinearMap)
include he in
private theorem read (i : A) : f [i] = e (Finsupp.single i 1) :=
  (unary_single _ _).symm.trans (LinearMap.congr_fun he _)
def back := inverseIso f e (read f e he)
def backTerms : List C → Letters k A := extract (back f e he).symm.toLinearMap
theorem back_bar : expand (backTerms f e he) = (back f e he).symm.toLinearMap := by
  apply expand_extract
  · exact inverse_coaugmentation f e (read f e he)
  · apply LinearMap.ext
    intro x
    exact inverse_is_coalgebra f e (read f e he) x
theorem back_strict (sf : Strict a c f) : Strict c a (backTerms f e he) := by
  constructor
  · rw [backTerms,extract,LinearEquiv.coe_coe,back,
      inverse_unit f e (read f e he) sf.unit,corestrict_word]
  · intro w h hn
    apply Finsupp.ext
    intro i
    rw [backTerms,extract,corestrict_coeff,coeff_eval,Finsupp.zero_apply]
    by_contra nz
    have hx := inverse_preserves_degenerate f e (read f e he) sf.higher sf.unit
      (supported_word ⟨h,hn⟩)
    have hh := (Finsupp.mem_supported k _).mp hx (Finsupp.mem_support_iff.mpr nz)
    exact (by simp : ¬ 2 ≤ [i].length) hh.2
theorem back_first : unary (backTerms f e he) = e.symm.toLinearMap := by
  apply Finsupp.lhom_ext
  intro i r
  rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by simp,map_smul,map_smul]
  congr 1
  rw [unary_single,backTerms,extract,LinearEquiv.coe_coe,back,
    ← show letter (Finsupp.single i 1 : Letters k C) = word [i] by
      rw [letter_single,one_smul],inverse_letters]
  exact LinearMap.congr_fun Model.corestrict_letter_id _
#print axioms back_bar
#print axioms back_strict
#print axioms back_first
end HigherReconstruction.HHPrimitive.Anchor
end
