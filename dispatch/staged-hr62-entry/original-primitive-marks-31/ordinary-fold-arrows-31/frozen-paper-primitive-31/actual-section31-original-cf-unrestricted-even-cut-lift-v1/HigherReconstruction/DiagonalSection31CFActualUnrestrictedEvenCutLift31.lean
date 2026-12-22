import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCut31
import HigherReconstruction.DiagonalNormalCutTaylor

/-! Actual unrestricted E₀ cohomology lift and boundary detection, in
one fixed internal/exterior slice and signed in the native convention. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.BarTriangular
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem unrestrictedEvenCut_lift31 (d a e : ℤ)
    (y : unrestrictedEvenSlice31 P (d+1) a e)
    (hy : dAt P .even d y.val = 0) :
    ∃ x : (Cut.source k I e ({a} : Set ℤ)).X (d+1),
      ∃ b : unrestrictedEvenSlice31 P d a e,
        (evenSliceSigned31 P (d+1) a e ((Cut.first P e ({a} : Set ℤ)).app (d+1) x)).val +
          dAt P .even (d-1) b.val = y.val := by
  let D := Cut.target k I e ({a} : Set ℤ)
  let f : D.X (d+1) := (evenSliceSigned31 P (d+1) a e).symm y
  have hf : evenSliceSigned31 P (d+1) a e f = y :=
    LinearEquiv.apply_symm_apply _ _
  have hc : D.d (d+1) f = 0 := by
    apply (evenSliceSigned31 P (d+1+1) a e).injective
    apply Subtype.ext
    rw [evenSliceSigned_diff31,map_zero]
    rw [hf]
    change dAt P .even (d+1-1) y.val = 0
    simpa only [add_sub_cancel_right] using hy
  obtain ⟨x,_,b,hb⟩ := (Cut.first_quasi P e ({a} : Set ℤ)).lift d f hc
  refine ⟨x, evenSliceSigned31 P d a e b,?_⟩
  have H := congrArg (fun u : D.X (d+1) => (evenSliceSigned31 P (d+1) a e u).val) hb
  rw [map_add,Submodule.coe_add,evenSliceSigned_diff31,hf] at H
  exact H

theorem unrestrictedEvenCut_detect31 (d a e : ℤ)
    (x : (Cut.source k I e ({a} : Set ℤ)).X (d+1)) (b : unrestrictedEvenSlice31 P d a e)
    (he : (evenSliceSigned31 P (d+1) a e ((Cut.first P e ({a} : Set ℤ)).app (d+1) x)).val =
      dAt P .even (d-1) b.val) : x = 0 := by
  let D := Cut.target k I e ({a} : Set ℤ)
  let q : D.X d := (evenSliceSigned31 P d a e).symm b
  have hq : evenSliceSigned31 P d a e q = b :=
    LinearEquiv.apply_symm_apply _ _
  have hb : D.d d q = (Cut.first P e ({a} : Set ℤ)).app (d+1) x := by
    apply (evenSliceSigned31 P (d+1) a e).injective
    apply Subtype.ext
    rw [evenSliceSigned_diff31,hq]
    exact he.symm
  obtain ⟨z,hz⟩ := (Cut.first_quasi P e ({a} : Set ℤ)).detect d x rfl ⟨q,hb⟩
  exact hz.symm

#print axioms unrestrictedEvenCut_lift31
#print axioms unrestrictedEvenCut_detect31
end HigherReconstruction.ContactFormal.HKR.CF.Array
