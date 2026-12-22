import HigherReconstruction.HHBarCharBiCuts

/-! Two-sided cochain evaluation via a single deconcatenation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable (D : RawDG k g)

abbrev Co (k A : Type*) [Field k] := V k A →ₗ[k] L k A

def conv (f h : Co k A) : Co k A :=
  (TensorProduct.lift D.mul).comp ((TensorProduct.map f h).comp deconcat)

theorem conv_one (f h : Co k A) : conv D f h 1 = D.mul (f 1) (h 1) := by
  rw [conv,LinearMap.comp_apply,LinearMap.comp_apply,deconcat_one,TensorProduct.map_tmul,
    TensorProduct.lift.tmul]

theorem conv_first (s : Module.End k (L k A)) (f : Co k A) (a : L k A) (w : V k A) :
    conv D (s.comp corestrict) f (letter a * w) = D.mul (s a) (f w) := by
  rw [conv,LinearMap.comp_apply,LinearMap.comp_apply]
  have h : TensorProduct.map (s.comp corestrict) f =
      (TensorProduct.map s f).comp (TensorProduct.map corestrict LinearMap.id) := by
    rw [← TensorProduct.map_comp,LinearMap.comp_id]
  rw [h,LinearMap.comp_apply,cut_first,TensorProduct.map_tmul,TensorProduct.lift.tmul]

theorem conv_last (f : Co k A) (w : V k A) (a : L k A) :
    conv D f corestrict (w * letter a) = D.mul (f w) a := by
  rw [conv,LinearMap.comp_apply,LinearMap.comp_apply]
  have h : TensorProduct.map f (corestrict (k:=k) (A:=A)) =
      (TensorProduct.map f (LinearMap.id : Module.End k (L k A))).comp
        (TensorProduct.map LinearMap.id corestrict) := by
    rw [← TensorProduct.map_comp,LinearMap.comp_id,LinearMap.id_comp]
  rw [h,LinearMap.comp_apply,cut_last,TensorProduct.map_tmul,TensorProduct.lift.tmul,
    LinearMap.id_apply]

theorem conv_scale (r : k) (f h : Co k A) :
    conv D (r • f) h = r • conv D f h := by
  rw [conv,conv,TensorProduct.map_smul_left,LinearMap.smul_comp,LinearMap.comp_smul]

theorem project_formula (v : V k A) :
    D.project v = -D.d (corestrict v) - conv D ((θ g 1).comp corestrict) corestrict v := by
  induction v using by_first with
  | zero => simp
  | add a b h j => simp only [map_add,h,j];abel
  | smul r i h => simp only [map_smul,h,smul_sub,smul_neg]
  | empty =>
    rw [RawDG.project,LinearMap.comp_apply,D.b_zero,map_zero,core_one,map_zero,conv_one,
      LinearMap.comp_apply,core_one,map_zero,neg_zero,sub_zero]
  | cons a w =>
    rw [conv_first,RawDG.project,LinearMap.comp_apply,b_first,map_sub,map_sub,map_neg,
      core_first,core_left,core_first,D.form.counit_zero,zero_smul,sub_zero,core_first,map_smul]

theorem conv_relative {z : Op k A} (hz : Form g p z) (f h : Co k A) (v : V k A) :
    conv D f h (z v) = conv D (f.comp z) h v + conv D (f.comp (signOp g p)) (h.comp z) v := by
  have e := hz.2.apply v
  simp only [conv,LinearMap.comp_apply,e,map_add]
  rw [← LinearMap.comp_apply (TensorProduct.map f h) (TensorProduct.map z LinearMap.id),
    ← TensorProduct.map_comp,LinearMap.comp_id,
    ← LinearMap.comp_apply (TensorProduct.map f h) (TensorProduct.map (signOp g p) z),
    ← TensorProduct.map_comp]

#print axioms project_formula
#print axioms conv_relative
end HigherReconstruction.Characteristic.DiagonalBar
