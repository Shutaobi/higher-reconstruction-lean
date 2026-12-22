import HigherReconstruction.OddRoofTailQuasi

/-! Correct a primitive on the literal even projection by the old odd
homotopy in one original slice. This is a relative statement on the
unrestricted cochains; in particular no tail is used to bound a primitive. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

omit [CharZero k] in
theorem actualSlice_sub31 {mode : Bool} {n a e : ℤ} {x y : Arrays P}
    (hx : Slice P mode n a e x) (hy : Slice P mode n a e y) :
    Slice P mode n a e (x-y) :=
  (slice_test P).mpr fun c i b =>
    ((slice_test P).mp hx c i b).sub ((slice_test P).mp hy c i b)

theorem actualOddSliceRelativeBoundary31 {p n a e : ℤ} {f t : Arrays P}
    (hf : f ∈ oddC P p) (hs : Slice P true n a e f) (hc : dAt P .odd p f = 0)
    (ht : t ∈ evenC P (p-1)) (hS : Slice P false (n-1) a e t)
    (he : dAt P .even (p-1) t = restrict P f) :
    ∃ g ∈ oddC P (p-1), Slice P true (n-1) a e g ∧ dAt P .odd (p-1) g = f := by
  refine ⟨totalH P p f + back P (p-1) t,
    (oddC P _).add_mem (totalH_mem P hf) (back_mem P ht).1,
    slice_sum P (slice_totalH P hs p) (slice_back P hS _),?_⟩
  change δ (d P) p f = 0 at hc
  change δ (dg₀ P) (p-1) t = restrict P f at he
  change δ (d P) (p-1) _ = _
  have h := total_homotopy P hf
  rw [hc,map_zero,add_zero] at h
  rw [map_add,h,back_chain P ht,sub_add_cancel,he,sub_add_cancel]

#print axioms actualSlice_sub31
#print axioms actualOddSliceRelativeBoundary31
end HigherReconstruction.OddRoof.Taylor.Prism
