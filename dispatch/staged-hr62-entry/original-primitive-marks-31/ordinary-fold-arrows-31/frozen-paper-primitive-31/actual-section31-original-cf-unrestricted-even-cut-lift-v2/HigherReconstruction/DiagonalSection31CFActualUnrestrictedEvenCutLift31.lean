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
  let E := evenSliceSigned31 P (d+1) a e
  let E' := evenSliceSigned31 P (d+1+1) a e
  let f : D.X (d+1) := E.symm y
  have hf : E f = y := E.apply_symm_apply y
  have hd : (E' (D.d (d+1) f)).val = dAt P .even (d+1-1) (E f).val :=
    evenSliceSigned_diff31 P (d+1) a e f
  have hcyc : dAt P .even (d+1-1) (E f).val = 0 := by
    rw [hf]
    simpa only [add_sub_cancel_right] using hy
  have hc : D.d (d+1) f = 0 := E'.injective (by
    rw [map_zero]
    apply Subtype.ext
    exact hd.trans hcyc)
  obtain ⟨x,_,b,hb⟩ := (Cut.first_quasi P e ({a} : Set ℤ)).lift d f hc
  let tx := (Cut.first P e ({a} : Set ℤ)).app (d+1) x
  let B := evenSliceSigned31 P d a e b
  have hBd : (E (D.d d b)).val = dAt P .even (d-1) B.val :=
    evenSliceSigned_diff31 P d a e b
  have hadd : (E (tx+D.d d b)).val = (E tx).val + (E (D.d d b)).val :=
    congrArg (fun u : unrestrictedEvenSlice31 P (d+1) a e => u.val) (E.map_add tx (D.d d b))
  have hsum : (E (tx+D.d d b)).val = (E f).val :=
    congrArg (fun u : D.X (d+1) => (E u).val) hb
  refine ⟨x,B,?_⟩
  change (E tx).val + dAt P .even (d-1) B.val = y.val
  rw [← hBd,← hadd,hsum,hf]

theorem unrestrictedEvenCut_detect31 (d a e : ℤ)
    (x : (Cut.source k I e ({a} : Set ℤ)).X (d+1)) (b : unrestrictedEvenSlice31 P d a e)
    (he : (evenSliceSigned31 P (d+1) a e ((Cut.first P e ({a} : Set ℤ)).app (d+1) x)).val =
      dAt P .even (d-1) b.val) : x = 0 := by
  let D := Cut.target k I e ({a} : Set ℤ)
  let E := evenSliceSigned31 P d a e
  let E' := evenSliceSigned31 P (d+1) a e
  let q : D.X d := E.symm b
  let tx := (Cut.first P e ({a} : Set ℤ)).app (d+1) x
  have hq : E q = b := E.apply_symm_apply b
  have hd : (E' (D.d d q)).val = dAt P .even (d-1) (E q).val :=
    evenSliceSigned_diff31 P d a e q
  have hbd : dAt P .even (d-1) (E q).val = (E' tx).val := by
    rw [hq]
    exact he.symm
  have hb : D.d d q = tx := E'.injective (Subtype.ext (hd.trans hbd))
  obtain ⟨z,hz⟩ := (Cut.first_quasi P e ({a} : Set ℤ)).detect d x rfl ⟨q,hb⟩
  exact hz.symm

#print axioms unrestrictedEvenCut_lift31
#print axioms unrestrictedEvenCut_detect31
end HigherReconstruction.ContactFormal.HKR.CF.Array
