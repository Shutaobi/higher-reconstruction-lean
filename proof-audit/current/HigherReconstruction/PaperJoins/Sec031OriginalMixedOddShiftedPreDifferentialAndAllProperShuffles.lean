import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalOddPrenormalizedAndPostShiftWithEmpty
import HigherReconstruction.HHAngularCFShuffle
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow






open Finset
set_option maxHeartbeats 1000000

private def genuineOddShiftedFace31 (P : Palette k I) (R : Grid.Table P)
    {n : ℕ} (X : Fin n→Weight.Key I) (s : Finset (Fin n)) : Arrays P :=
  Weight.χ k (Stokes.cross X s) • (Weight.χ k (Grid.index (Grid.sublist X s)-1) •
    br P .odd (Grid.index (Grid.sublist X s)) (Grid.index (Grid.sublist X sᶜ))
      (R (Grid.sublist X s)) (R (Grid.sublist X sᶜ)))

/-- All and only the proper ordered shuffles of the original odd table.
In particular, this does not smuggle in a second Hochschild differential. -/
def genuineOddProperShiftedFaces31 (P : Palette k I) (R : Grid.Table P)
    {n : ℕ} (X : Fin n→Weight.Key I) : Arrays P :=
  (2:k)⁻¹ • ∑ s : Finset (Fin n), if s=∅ ∨ s=univ then 0 else genuineOddShiftedFace31 P R X s

omit [CharZero k] in
private theorem trueOddShiftedSkew31 (P : Palette k I) (p q : ℤ) (x y : Arrays P) :
    Weight.χ k (p-1) • br P .odd p q x y =
      Weight.χ k ((p-1)*(q-1)) • (Weight.χ k (q-1) • br P .odd q p y x) := by
  rw [br,Taylor.skew,smul_neg,smul_smul,smul_smul,← neg_smul]
  have e : -(Weight.χ k (p-1) * Weight.χ k (p*q)) =
      Weight.χ k ((p-1)*(q-1)) * Weight.χ k (q-1) := by
    rw [← Weight.sign_sum,← Weight.sign_step,← Weight.sign_sum]
    apply Weight.sign_congr
    rw [show p-1+p*q+1 = (p-1)*(q-1)+(q-1)+2*p by ring]
    omega
  change -(Weight.χ k (p-1) * Weight.χ k (p*q)) • _ = _
  rw [e]

private theorem genuineOddActualShuffleComplement31 (P : Palette k I) (R : Grid.Table P)
    {n : ℕ} (X : Fin n→Weight.Key I) (s : Finset (Fin n)) :
    genuineOddShiftedFace31 P R X s = genuineOddShiftedFace31 P R X sᶜ := by
  unfold genuineOddShiftedFace31
  rw [compl_compl,trueOddShiftedSkew31,smul_smul,Stokes.block_degree,
    Stokes.block_degree,Stokes.cross_sign]

private theorem genuineOddFirstLastOriginalDifferential31 (P : Palette k I) (R : Grid.Table P)
    (h₀ : R []=mu₁ P) {n : ℕ} (X : Fin n→Weight.Key I) :
    genuineOddShiftedFace31 P R X ∅ =
       dAt P .odd (Grid.index (List.ofFn X)) (R (List.ofFn X)) ∧
    genuineOddShiftedFace31 P R X univ =
       dAt P .odd (Grid.index (List.ofFn X)) (R (List.ofFn X)) := by
  have χ₀ : Weight.χ k 0=1 := by simp [Weight.χ]
  have left : genuineOddShiftedFace31 P R X ∅=
      dAt P .odd (Grid.index (List.ofFn X)) (R (List.ofFn X)) := by
    rw [genuineOddShiftedFace31,Stokes.sublist_empty,compl_empty,Stokes.sublist_full,
      show Stokes.cross X ∅=0 by simp [Stokes.cross],χ₀,one_smul,
      show Grid.index ([] : List (Weight.Key I))=1 by simp [Grid.index],sub_self,χ₀,one_smul,h₀]
    change Taylor.bracket (wt true P.g) 1 _ (mu₁ P) _ = Taylor.δ (dg₁ P) _ _
    rw [Taylor.δ_eval,Taylor.dg₁_m]
    rfl
  exact ⟨left,by rw [genuineOddActualShuffleComplement31,compl_univ,left]⟩

/-- Deleting the two empty-block faces leaves the genuine Hochschild differential
of the *odd* Clifford multiplication and the bracket of precisely the proper faces.
The two identical extremal faces each occur once, cancelling the 1/2. -/
theorem actual_odd_shifted_target_is_original_differential_plus_proper_faces31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) :
    let R := genuineOriginalSuspendedOddRow31 A o P
    originalShiftedOddOuter31 A o P X =
     dAt P .odd (Grid.index (List.ofFn X)) (R (List.ofFn X)) + genuineOddProperShiftedFaces31 P R X := by
  classical
  let R := genuineOriginalSuspendedOddRow31 A o P
  let D := dAt P .odd (Grid.index (List.ofFn X)) (R (List.ofFn X))
  change originalShiftedOddOuter31 A o P X=D+genuineOddProperShiftedFaces31 P R X
  have hs : originalShiftedOddOuter31 A o P X =
        (2:k)⁻¹ • ∑s : Finset (Fin n), genuineOddShiftedFace31 P R X s := by
    let B : List (Weight.Key I) → List (Weight.Key I) → Arrays P := fun a b =>
      Weight.χ k (Grid.index a-1) • br P .odd (Grid.index a) (Grid.index b) (R a) (R b)
    exact congrArg (fun v : Arrays P => (2:k)⁻¹ • v) (Grid.Sym.signed_sum k X B).symm
  obtain ⟨h₀,h₁⟩ := genuineOddFirstLastOriginalDifferential31 P R
    (genuine_actual_zeroth_shifted_odd_row_is_its_DG_multiplication31 A o P) X
  have ne : (∅ : Finset (Fin n)) ≠ univ := by
    intro e
    have v := mem_univ (⟨0,hn⟩ : Fin n)
    rw [← e] at v
    exact notMem_empty _ v
  have split (s : Finset (Fin n)) : genuineOddShiftedFace31 P R X s =
      (if s=∅ then D else 0)+(if s=univ then D else 0)+
      (if s=∅ ∨ s=univ then 0 else genuineOddShiftedFace31 P R X s) := by
    by_cases e : s=∅
    · subst s
      simpa [ne,D] using h₀
    by_cases e' : s=univ
    · subst s
      simpa [ne.symm,D] using h₁
    simp [e,e']
  have hj : (∑s : Finset (Fin n), genuineOddShiftedFace31 P R X s)=
      D+D+∑s : Finset (Fin n), if s=∅ ∨ s=univ then 0 else genuineOddShiftedFace31 P R X s := by
    calc
      _ = ∑s : Finset (Fin n), ((if s=∅ then D else 0)+(if s=univ then D else 0)+
          (if s=∅ ∨ s=univ then 0 else genuineOddShiftedFace31 P R X s)) :=
        sum_congr rfl (fun s _=>split s)
      _ =_ := by simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  rw [hs,hj,smul_add,← two_smul k,inv_smul_smul₀ (by norm_num : (2:k)≠0)]
  rfl

/-- An exact IFF: no unshifted Stokes identity is assumed on the mixed side.
Each source term in Stokes.source has at least one input (t :: complement). -/
theorem original_odd_CF7_on_all_words_iff_genuine_Hochschild_Linfty_basis_equation31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) :
    (actual_odd_post_seven31 A o P X =
       Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X) ↔
    (let R := genuineOriginalSuspendedOddRow31 A o P
     dAt P .odd (Grid.index (List.ofFn X)) (R (List.ofFn X)) +
       genuineOddProperShiftedFaces31 P R X=Stokes.source R o X) := by
  have h := actual_both_converted_CF7_sides_have_the_same_negative_sign31 A o P X
  have t := actual_odd_shifted_target_is_original_differential_plus_proper_faces31 A o P hn X
  constructor
  · intro e
    have e' := congrArg (fun y:Arrays P=>Unsuspend.move (wt true P.g) y) e
    change Unsuspend.move (wt true P.g) (actual_odd_post_seven31 A o P X) =
      Unsuspend.move (wt true P.g) (Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X) at e'
    rw [h.1,h.2,neg_inj] at e'
    exact t.symm.trans e'
  · intro e
    have e' := congrArg Neg.neg (t.trans e)
    have z := h.1.trans (e'.trans h.2.symm)
    exact (Unsuspend.shunt_twice _ _).symm.trans
      ((congrArg (fun y:Arrays P=>Unsuspend.move (wt true P.g) y) z).trans (Unsuspend.shunt_twice _ _))

#print axioms genuineOddFirstLastOriginalDifferential31
#print axioms actual_odd_shifted_target_is_original_differential_plus_proper_faces31
#print axioms original_odd_CF7_on_all_words_iff_genuine_Hochschild_Linfty_basis_equation31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
