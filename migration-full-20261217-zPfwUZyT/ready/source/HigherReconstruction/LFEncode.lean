import HigherReconstruction.LFPhase

/-! Encode the actual unsuspended twisting equation on the chosen raw
basis. This gives the entire chain equation, not just its first row. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open ContactDescent.Small.SelectedCells HHBarMap.DGSide
open Characteristic.Unfold COS.Back HHArityCone BarStageRestriction BarNormalizedDefect
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 75000
set_option maxRecDepth 3400
variable {k A : Type u} [Field k] {X : Live k} {g : A → ℤ}
  {m : List A → Letters k A}
namespace Coordinates
variable (P : Coordinates X) (f : Words k A →ₗ[k] X.val.T)

def encode (l : List A) : Letters k P.I := P.r.symm (f (word l))

theorem encode_grade (hf : Weight X.val g 1 f) : Graded g P.w (P.encode f) := by
  intro l _ i hi
  have h := P.coeff _ _ (hf l) i hi
  rw [w,h,add_sub_cancel_right]

theorem encode_strict {u : A} (unit : f (word [u]) = 1)
    (rest : ∀ l, u ∈ l → 2 ≤ l.length → f (word l) = 0) :
    Strict u P.u (P.encode f) := by
  constructor
  · rw [encode,unit,← P.actual_unit,LinearEquiv.symm_apply_apply]
  · intro l h n
    rw [encode,rest l h n,map_zero]

theorem encode_read (hf : f (word []) = 0) :
    P.take.comp (expand (P.encode f)) = f := by
  rw [take,LinearMap.comp_assoc,corestrict_expand]
  apply ext_word
  intro l
  rw [LinearMap.comp_apply,taylor_word,LinearEquiv.coe_coe]
  match l with
  | [] => exact (map_zero _).trans hf.symm
  | _::_ => exact P.r.apply_symm_apply _

theorem encode_chain (hf : f (word []) = 0) (hg : Weight X.val g 1 f)
    (ht : f.comp (insertionBar g m) = -(X.val.d.comp f) + quadratic g f) :
    (expand (P.encode f)).comp (insertionBar g m) =
      P.differential.comp (expand (P.encode f)) := by
  have q : (quadratic P.w P.take).comp (expand (P.encode f)) = quadratic g f := by
    rw [quadratic,quadratic,conv_pre _ _ _ (expand_is_coalgebra _),LinearMap.comp_assoc,
      parity_expand (P.encode_grade f hg),← LinearMap.comp_assoc,P.encode_read f hf]
  have r : (P.take.comp P.differential).comp (expand (P.encode f)) =
      (P.take.comp (expand (P.encode f))).comp (insertionBar g m) := by
    rw [P.twisting,LinearMap.add_comp,LinearMap.neg_comp,LinearMap.comp_assoc,
      q,P.encode_read f hf,ht]
  symm
  apply (corestrict_defect_iff _ _ _ (P.encode_grade f hg)
    (insertion_odd g m) (insertion_odd P.w P.raw)).mp
  rw [defect,LinearMap.comp_sub,sub_eq_zero]
  apply LinearMap.ext
  intro z
  apply P.r.injective
  exact LinearMap.congr_fun r z

#print axioms encode
#print axioms encode_grade
#print axioms encode_strict
#print axioms encode_read
#print axioms encode_chain
end Coordinates
end HigherReconstruction.HHPrimitive.Anchor.Local
end
