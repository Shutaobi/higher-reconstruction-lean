import HigherReconstruction.PaperJoins.Sec031CF9ChosenPalettePhysicalDomain
import HigherReconstruction.DiagonalAngularCFOrderedBasis

/-! The original chosen ground basis really lies on the usual CF
polynomial open chart at its exact Fourier and exterior degrees.
This does not compare a Chow/measure functional or assume a Taylor law. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

/-- The realizing linear combination is definitionally CF9PBW_realize31
of the receiving-word proof. No comparison to an abstract basis or to
another directed graph is a hypothesis. -/
theorem CF9_chosen_physical_joint_coefficients31 (o : Weight.Labels I) (P : Palette k I)
    (x : E P) (hx : 0 ≤ x.2) :
    ∃ f : (ℕ × Finset I) →₀ k,
      Finsupp.linearCombination k (fun p : ℕ × Finset I =>
        Weight.CellLink.joint o k ((p.1:ℤ),p.2)) f = P.basic x ∧
      ∀ p ∈ f.support, (p.1:ℤ) = x.2 ∧ (p.2.card:ℤ) = Taylor.exterior P x := by
  classical
  let Q := Unsuspend.Scalar.palette (k:=k) o
  let sel : Finset I ≃ Q.S := Unsuspend.Scalar.selectedLabels (k:=k) o
  let c : E Q →₀ k := Q.basic.repr (P.basic x)
  let idx (z : E Q) : ℕ × Finset I := (x.2.toNat,sel.symm z.1)
  let f : (ℕ × Finset I) →₀ k := ∑ z ∈ c.support, Finsupp.single (idx z) (c z)
  have per (B : Palette k I) (z : E B) :
      Taylor.internal B false z - Taylor.exterior B z = 2*z.2 := by
    change ((B.size z.1:ℤ)-1+2*z.2+1) - (B.size z.1:ℤ) = _
    omega
  have tags (z : E Q) (hz : z ∈ c.support) :
      z.2=x.2 ∧ (((sel.symm z.1).card:ℕ):ℤ) = Taylor.exterior P x := by
    have h := Hom.coord Q (Hom.basic P x) z hz
    have hi : Taylor.internal Q false z = Taylor.internal P false x := congrArg Prod.fst h
    have he : Taylor.exterior Q z = Taylor.exterior P x := congrArg Prod.snd h
    have pz := per Q z
    have px := per P x
    have hs := Unsuspend.Scalar.selected_size (k:=k) o (sel.symm z.1)
    change Q.size (sel (sel.symm z.1)) = (sel.symm z.1).card at hs
    rw [sel.apply_symm_apply] at hs
    refine ⟨by omega,?_⟩
    rw [←hs]
    exact he
  have realizing (z : E Q) (hz : z ∈ c.support) :
      Weight.CellLink.joint o k (((idx z).1:ℤ),(idx z).2) = Q.basic z := by
    have hv := Unsuspend.Scalar.selected_val (k:=k) o (sel.symm z.1)
    change ((sel (sel.symm z.1)).val : Exterior k I) = _ at hv
    rw [sel.apply_symm_apply] at hv
    rw [Weight.CellLink.joint_eq,Q.basic_eq]
    change period k (x.2.toNat:ℤ) • Weight.CellLink.vector o k (sel.symm z.1) =
      period k z.2 • (z.1 : Exterior k I)
    rw [Int.toNat_of_nonneg hx,(tags z hz).1,←hv]
  refine ⟨f,?_,?_⟩
  · unfold f
    rw [map_sum]
    calc
      _ = ∑ z ∈ c.support, c z • Q.basic z := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finsupp.linearCombination_single,realizing z hz]
      _ = P.basic x := Q.basic.linearCombination_repr (P.basic x)
  · intro p hp
    by_contra h
    apply (Finsupp.mem_support_iff.mp hp)
    change (Finsupp.lapply p : ((ℕ × Finset I) →₀ k) →ₗ[k] k)
      (∑ z ∈ c.support, Finsupp.single (idx z) (c z)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro z hz
    apply Finsupp.single_eq_of_ne'
    intro eq
    apply h
    rw [←eq]
    exact ⟨Int.toNat_of_nonneg hx,(tags z hz).2⟩

#print axioms CF9_chosen_physical_joint_coefficients31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end
