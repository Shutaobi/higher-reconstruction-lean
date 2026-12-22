import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCut31
import HigherReconstruction.DiagonalNormalCutTaylor
import HigherReconstruction.DiagonalSection31LinearCutLiftCoordinates31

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
  let M₀ := unrestrictedEvenSlice31 P d a e
  let M₁ := unrestrictedEvenSlice31 P (d+1) a e
  let M₂ := unrestrictedEvenSlice31 P (d+1+1) a e
  let i₀ := evenSliceSigned31 P d a e
  let i₁ := evenSliceSigned31 P (d+1) a e
  let i₂ := evenSliceSigned31 P (d+1+1) a e
  let L₀ := dAt P .even (d-1)
  let L₁ := dAt P .even d
  have s₀ (b : D.X d) : M₁.subtype (i₁ (D.d d b)) = L₀ (M₀.subtype (i₀ b)) :=
    evenSliceSigned_diff31 P d a e b
  have s₁ (b : D.X (d+1)) :
      M₂.subtype (i₂ (D.d (d+1) b)) = L₁ (M₁.subtype (i₁ b)) := by
    have h : M₂.subtype (i₂ (D.d (d+1) b)) =
        dAt P .even (d+1-1) (M₁.subtype (i₁ b)) :=
      evenSliceSigned_diff31 P (d+1) a e b
    simpa only [add_sub_cancel_right] using h
  exact HigherReconstruction.DiagonalTower.liftInLinearCoordinates31
    (Cut.first_quasi P e ({a} : Set ℤ)) d i₀ i₁ i₂
    M₀.subtype M₁.subtype M₂.subtype L₀ L₁ (fun _ _ h => Subtype.ext h) s₀ s₁ y hy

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
