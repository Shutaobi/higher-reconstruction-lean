import HigherReconstruction.PaperJoins.Sec025OriginalManyCOSAdapter

/-! For the actual target DG grid, the projected bar differential sees
EXACTLY the first two tensor-length components. Higher components of the
external coalgebra map never need to be compared as entire output words. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery PointRecovery.Morita BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
variable {k A O : Type} [Field k]

/-- The two-letter read of an arbitrary bar series of finite support:
deconcatenate and retain one true cogenerator on each side. -/
def actualCOSTwoCogenerators21 (k A : Type) [Field k] :
    Words k A →ₗ[k] Letters k A ⊗[k] Letters k A :=
  (TensorProduct.map (corestrict : Words k A →ₗ[k] Letters k A)
    (corestrict : Words k A →ₗ[k] Letters k A)).comp deconcat

private theorem notTwoTensor21 (l r : List A) (ne : (l ++ r).length ≠ 2) :
    corestrict (word (k:=k) l) ⊗ₜ[k] corestrict (word (k:=k) r) = 0 := by
  cases l with
  | nil => simp [corestrict_word]
  | cons a l =>
    cases l with
    | cons c l => simp [corestrict_word]
    | nil =>
      cases r with
      | nil => simp [corestrict_word]
      | cons b r =>
        cases r with
        | nil => exact (ne rfl).elim
        | cons c r => simp [corestrict_word]

theorem actualCOSTwoCogenerators_notTwo21 (w : List A) (ne : w.length ≠ 2) :
    actualCOSTwoCogenerators21 k A (word w) = 0 := by
  unfold actualCOSTwoCogenerators21
  rw [LinearMap.comp_apply,deconcat_word,map_list_sum]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp hz
  obtain ⟨⟨l,r⟩,hp,rfl⟩ := List.mem_map.mp hr
  rw [TensorProduct.map_tmul]
  apply notTwoTensor21
  rwa [mem_splits.mp hp]

theorem actualCOSTwoCogenerators_pair21 (a b : A) :
    actualCOSTwoCogenerators21 k A (word [a,b]) =
      (Finsupp.single a 1) ⊗ₜ[k] (Finsupp.single b 1) := by
  unfold actualCOSTwoCogenerators21
  rw [LinearMap.comp_apply,deconcat_word]
  simp [splits,corestrict_word]

variable {C : Category.{0,0,1} k} {objects : O → C.Obj}

/-- The target already IS dg: the linear and binary operations are the
original Grid.diffAt and signed Grid.prodAt, not operations chosen here. -/
theorem actualCOSGridTaylor_linear_binary21 (D : Grid C objects) :
    taylor D.raw = (unary D.raw).comp corestrict +
      (TensorProduct.lift (Rectifier.pair D.raw)).comp (actualCOSTwoCogenerators21 k D.Key) := by
  apply HHBarMap.ext_word
  intro w
  simp only [LinearMap.add_apply,LinearMap.comp_apply]
  cases w with
  | nil =>
    rw [actualCOSTwoCogenerators_notTwo21 ([] : List D.Key) (by simp),corestrict_word,taylor_word]
    simp
  | cons a w =>
    cases w with
    | nil =>
      rw [actualCOSTwoCogenerators_notTwo21 [a] (by simp),corestrict_word,taylor_word,
        unary_single,map_zero,add_zero]
    | cons b w =>
      cases w with
      | nil =>
        rw [actualCOSTwoCogenerators_pair21,corestrict_word,taylor_word,map_zero,zero_add,
          TensorProduct.lift.tmul,Rectifier.pair_single]
      | cons c t =>
        rw [actualCOSTwoCogenerators_notTwo21 (a::b::c::t) (by simp),corestrict_word,taylor_word]
        simp [Grid.raw]

theorem actualCOSGridSignedTaylor_eq_of_one_two21 (D : Grid C objects) {x y : Words k D.Key}
    (one : corestrict x = corestrict y)
    (two : actualCOSTwoCogenerators21 k D.Key x = actualCOSTwoCogenerators21 k D.Key y) :
    taylor (-D.raw) x = taylor (-D.raw) y := by
  rw [signed_taylor]
  simp only [LinearMap.neg_apply,actualCOSGridTaylor_linear_binary21,
    LinearMap.add_apply,LinearMap.comp_apply,one,two]

/-- Only ask the external functor on its own composable words. The
extension outside those words, used internally in on_words, is the
project's proved zero-extension, not further information about COS. -/
theorem actualCOS_signedCogenerator_to_gridDG21 {H : Incidence A O} {g : A → ℤ}
    {u : O → A} {m : Ops k A} (D : Grid C objects) (W : Objectwise H g u m)
    (f : HomRows H g C objects) (rows : Rows H g (-m) (-D.raw) (encode D f))
    {i j : O} {w : List A} (_path : H.Path i j w) (_ne : w ≠ []) :
    expand (encode D f) (insertionBar g (-m) (word w)) =
      insertionBar D.g (-D.raw) (expand (encode D f) (word w)) := by
  have mt : IncidenceRow H H m := by
    intro v x y p a ha
    exact W.typed p a ha
  have cc : CoalChain g D.g m D.raw (encode D f) :=
    on_words mt W.off (encode_typed D f) (encode_off D f) (off_grid D)
      (encode_grade D f) (rows_neg_iff.mp rows)
  simpa only [signed_insert,LinearMap.neg_apply,map_neg] using
    congrArg (fun x : Words k D.Key => -x) (cc w)

#print axioms actualCOSGridTaylor_linear_binary21
#print axioms actualCOSGridSignedTaylor_eq_of_one_two21
#print axioms actualCOS_signedCogenerator_to_gridDG21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end