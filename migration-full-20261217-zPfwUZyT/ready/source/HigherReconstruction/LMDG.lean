import HigherReconstruction.LMGrid
/-! The actual dg bar equation in every entry, including padding N<3.
We never extend the arity cut from a bogus N=2 to N≥3. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

theorem empty_path (δ : Mat k A N) (h : Upper δ) (i j : Fin N) :
    counit k A (paths δ i j) = if i=j then 1 else 0 := by
  rw [step δ h,map_add,map_sum]
  by_cases e : i=j <;> simp [e]

namespace Grid
variable (D : Grid M X)

theorem head_atom (a : D.Key) (z : Words k D.Key) :
    taylor D.raw (word [a] * z) = counit k D.Key z • D.raw [a] +
      Rectifier.pair D.raw (Finsupp.single a 1) (corestrict z) := by
  have eq : (taylor D.raw).comp (LinearMap.mul k _ (word [a])) =
      (counit k D.Key).toLinearMap.smulRight (D.raw [a]) +
      (Rectifier.pair D.raw (Finsupp.single a 1)).comp corestrict := by
    apply HHBarMap.ext_word
    intro w
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.mul_apply',
      LinearMap.smulRight_apply,AlgHom.toLinearMap_apply,← word_append,
      taylor_word,corestrict_word,counit_word]
    match w with
    | [] => simp
    | [b] => simp [Rectifier.pair_single]
    | b::c::l => simp [raw]
  exact LinearMap.congr_fun eq z

theorem head (a : Letters k D.Key) (z : Words k D.Key) :
    taylor D.raw (letter a * z) = counit k D.Key z • unary D.raw a +
      Rectifier.pair D.raw a (corestrict z) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,add_mul,smul_add,hx,hy,LinearMap.add_apply]
    abel
  | single a r =>
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp]
    simp only [map_smul,smul_mul_assoc,letter_single,one_smul,D.head_atom,
      unary_single,LinearMap.smul_apply,smul_add]
    rw [smul_comm]

theorem dg_curve (δ : Mat k D.Key N) (up : Upper δ) (i j : Fin N) :
    curved D.raw δ i j =
      unary D.raw (δ i j) + ∑ v, Rectifier.pair D.raw (δ i v) (δ v j) := by
  rw [← image_eq δ D.raw rfl,image,step δ up i j,map_add,map_sum]
  have e : taylor D.raw (if i=j then (1 : Words k D.Key) else 0) = 0 := by
    split
    · rw [← word_nil,taylor_word]
    · exact map_zero _
  simp only [e,zero_add,D.head,empty_path δ up,first δ up,Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro v _ hv
    simp [hv]

#print axioms dg_curve
end Grid

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
