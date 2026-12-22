import HigherReconstruction.PaperJoins.Sec025COSOrdinaryMuActualObjectDegreeChains
import HigherReconstruction.PaperJoins.Sec025COSOriginalOrdinaryGenuineSourceUnit

/-! Arbitrary homogeneous x and both literal unit tensors in COS 1.9.
These are true ordinary Hom outputs (underlying typed HomLabel Finsupp);
the two displayed output degrees are both the original p by arithmetic. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A}

private abbrev genuineE21 (W : Objectwise H g u m) (i : O) :=
  unitCell (k:=k) (labels H g i i) (W.corner_unit i) (W.corner_unit_degree i)
private def trueMarkIndex21 (W : Objectwise H g u m) (i : O) : PhysicalSourceSlot21 H g i i 0 :=
  ⟨W.corner_unit i,W.corner_unit_degree i⟩

private theorem trueMarkBasis21 (W : Objectwise H g u m) (i : O) :
    (originalCOSHomCoordinates21 k H g i i 0).symm (Finsupp.single (trueMarkIndex21 W i) 1) =
      genuineE21 W i := by
  apply Subtype.ext
  exact Finsupp.supportedEquivFinsupp_symm_single (R:=k)
    {b : HomLabel H i i | labels H g i i b=(0:ℤ)-1} (trueMarkIndex21 W i) (1:k)

private theorem twoSlotsRead21 (W : Objectwise H g u m) (i j t : O) (p q : ℤ)
    (a : PhysicalSourceSlot21 H g i j p) (b : PhysicalSourceSlot21 H g j t q) :
    mixed H i t (actualOrdinaryCOS_mu_on_object_chain21 W i j p [(t,q)]
      ((originalCOSHomCoordinates21 k H g i j p).symm (Finsupp.single a 1) ⊗ₜ[k]
       (originalCOSHomCoordinates21 k H g j t q).symm (Finsupp.single b 1))).val =
    koszulSign k (cosDesuspGamma21 g [a.val.val,b.val.val]) • m [a.val.val,b.val.val] := by
  let P := physicalChainBasis21 k H g i j p [(t,q)]
  let L := originalCOSHomCoordinates21 k H g i j p
  let R := originalCOSHomCoordinates21 k H g j t q
  have e : L.symm (Finsupp.single a 1) ⊗ₜ[k] R.symm (Finsupp.single b 1) =
      P.symm (Finsupp.single (a,b) 1) := by
    apply P.injective
    rw [LinearEquiv.apply_symm_apply]
    change _root_.finsuppTensorFinsupp' k _ _ ((TensorProduct.congr L R)
      (L.symm (Finsupp.single a 1) ⊗ₜ[k] R.symm (Finsupp.single b 1))) = _
    rw [TensorProduct.congr_tmul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      _root_.finsuppTensorFinsupp'_single_tmul_single,one_mul]
  rw [show (originalCOSHomCoordinates21 k H g i j p).symm (Finsupp.single a 1) ⊗ₜ[k]
    (originalCOSHomCoordinates21 k H g j t q).symm (Finsupp.single b 1) = _ from e]
  exact actualOrdinaryCOS_object_chain_atom21 W i j p [(t,q)] (a,b)

theorem actualOrdinaryCOS_binaryUnits_on_true_Hom21 (W : Objectwise H g u m)
    (i j : O) (p : ℤ) (v : (zeroCode k (labels H g i j)).X p) :
    (actualOrdinaryCOS_mu_on_object_chain21 W i i 0 [(j,p)] (genuineE21 W i ⊗ₜ[k] v)).val = v.val ∧
    (actualOrdinaryCOS_mu_on_object_chain21 W i j p [(j,0)] (v ⊗ₜ[k] genuineE21 W j)).val = v.val := by
  let E := originalCOSHomCoordinates21 k H g i j p
  let rd := (mixed H i j).comp ((Fiber k (labels H g i j) (p-1)).subtype)
  let ol := (Fiber k (labels H g i j) ((physicalChainDegree21 0 [(j,p)]+2)-1)).subtype
  let or' := (Fiber k (labels H g i j) ((physicalChainDegree21 p [(j,0)]+2)-1)).subtype
  let FL := (mixed H i j).comp (ol.comp ((actualOrdinaryCOS_mu_on_object_chain21 W i i 0 [(j,p)]).comp
    ((TensorProduct.mk k _ _) (genuineE21 W i))))
  let FR := (mixed H i j).comp (or'.comp ((actualOrdinaryCOS_mu_on_object_chain21 W i j p [(j,0)]).comp
    ((TensorProduct.mk k _ _).flip (genuineE21 W j))))
  have atom (z : PhysicalSourceSlot21 H g i j p) :
      FL (E.symm (Finsupp.single z 1)) = rd (E.symm (Finsupp.single z 1)) ∧
      FR (E.symm (Finsupp.single z 1)) = rd (E.symm (Finsupp.single z 1)) := by
    have one : (E.symm (Finsupp.single z (1:k))).val = Finsupp.single z.val 1 :=
      Finsupp.supportedEquivFinsupp_symm_single (R:=k) {b : HomLabel H i j | labels H g i j b=p-1} z (1:k)
    have zr : rd (E.symm (Finsupp.single z 1)) = Finsupp.single z.val.val 1 := by
      change mixed H i j (E.symm (Finsupp.single z 1)).val = _
      rw [one,mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    have left := actualOrdinaryCOS_left_mark21 W z.val.val
    have right := actualOrdinaryCOS_right_mark21 W z.val.val
    rw [actualOrdinaryCOSSourceOp_coordinates21,z.val.property.1] at left
    rw [actualOrdinaryCOSSourceOp_coordinates21,z.val.property.2] at right
    have atL := twoSlotsRead21 W i i j 0 p (trueMarkIndex21 W i) z
    have atR := twoSlotsRead21 W i j j p 0 z (trueMarkIndex21 W j)
    rw [trueMarkBasis21] at atL atR
    exact ⟨atL.trans (left.trans zr.symm),atR.trans (right.trans zr.symm)⟩
  have el : FL = rd := (Module.Basis.ofRepr E).ext (fun z => (atom z).1)
  have er : FR = rd := (Module.Basis.ofRepr E).ext (fun z => (atom z).2)
  have inj := Finsupp.mapDomain_injective (M:=k) (f:=(Subtype.val : HomLabel H i j → A)) Subtype.val_injective
  exact ⟨inj (LinearMap.congr_fun el v),inj (LinearMap.congr_fun er v)⟩

#print axioms actualOrdinaryCOS_binaryUnits_on_true_Hom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end