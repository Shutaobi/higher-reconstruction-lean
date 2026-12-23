import HigherReconstruction.PaperJoins.Sec031LiteralCF9PhysicalOrderedGraphProducer
import HigherReconstruction.HHAngularCFIntrinsic
import Mathlib.Algebra.DirectSum.Module

/-! The positive linear corestriction of the literal CF operator on homogeneous
physical inputs. In the literature application k=ℝ, W is the same oriented
configuration integral for every input. No identity of two composites is a premise. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic HigherReconstruction.BarTriangular
open HigherReconstruction.BarCoderivation PolyComparison.Flow PolyComparison
open Grid.CFSource
open scoped Classical DirectSum
open Grid Grid.Sym Grid.Sym.Power
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ}

/-- The (9) operator before choosing any labels, palette, input tensor or output
coordinate. dg and df are the actual homogeneous degrees of the ordered factors. -/
def cf9PhysicalTopLinear31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    (dg : Fin (b+1) → ℤ) (df : Fin m → ℤ) : Space k I b m →ₗ[k] Exterior k I :=
  ∑ s : Top b m,
    (W b m s * Weight.χ k (((∑ i, dg i) - 1) * (m : ℤ) - exchanges b m)) •
      ((finish (k:=k) (Relabel.project o)).comp
        (cf9OrderedWord31 (k:=k) o (frame s) (Sum.elim dg df) (reverseSlots b m)) :
          Space k I b m →ₗ[k] Exterior k I)

/-- Restriction to the literal monomial input; its ground factors have no dual
variables. In particular it does not call fixedMomentRows31 or any Seven. -/
def cf9PhysicalBasisRows31 (W : (b m : ℕ) → Top b m → k)
    (o : Weight.Labels I) (P : Palette k I) : Grid.Table P
  | [] => 0
  | a::l => fun w => P.basic.repr
      (cf9PhysicalTopLinear31 W o
        (fun i : Fin (l.length+1) => Grid.deg ((a::l).get i) + 1)
        (Taylor.internal P false ∘ w.get)
        (word (Sum.elim (Grid.CFSource.ordinary k o ∘ (a::l).get)
          (fun i => Relabel.slot o 0 (P.basic (w.get i))))))

theorem cf9PhysicalBasisRows_read31 (W : (b m : ℕ) → Top b m → k)
    (o : Weight.Labels I) (P : Palette k I) :
    cf9PhysicalBasisRows31 W o P = fixedMomentRows31 W o P := by
  funext js w
  cases js with
  | nil => rfl
  | cons a l =>
    unfold cf9PhysicalBasisRows31 fixedMomentRows31
    apply congrArg (fun v : Exterior k I => P.basic.repr v)
    simp only [cf9PhysicalTopLinear31, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, cf9OrderedWord_eq31, sign9, degrees, start]


/-- The scalar corestriction on the *pointed direct sum*. Its zeroth summand in
this indexing is source arity ONE; the ordinary product is not a Taylor value here. -/
def cf9PointedRead31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    (P : Palette k I) (w : List (E P)) (y : E P) :
    (⨁ r : ℕ, Grid.Sym.Power.Inv k I (r+1)) →ₗ[k] k :=
  let ev : Arrays P →ₗ[k] k :=
    { toFun := fun F => (F w) y, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  DirectSum.toModule k ℕ k (fun r => ev.comp
    (Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) (r+1)))

/-- Actual iota_r N_r, not a quotient word or a normalized substitute. -/
theorem cf9Pointed_lof_norm31 (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I)
    (P : Palette k I) (X : Fin (b+1) → Weight.Key I) (w : List (E P)) (y : E P) :
    cf9PointedRead31 W o P w y
      (DirectSum.lof k ℕ (fun r => Grid.Sym.Power.Inv k I (r+1)) b (polarized k X)) =
      (((((b+1).factorial : k)⁻¹) • ∑ σ : Equiv.Perm (Fin (b+1)),
        orientation k X σ • fixedMomentRows31 W o P (List.ofFn (X ∘ σ))) w) y := by
  rw [cf9PointedRead31, DirectSum.toModule_lof]
  change (Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) (b+1) (polarized k X) w) y = _
  rw [Grid.Sym.Power.evaluate_word, cf9PhysicalBasisRows_read31, Grid.Sym.average_at]

/-- For physical W, hm is precisely the last field of the single global chart
witness. No operator equality, projected equation (7), or exchange hypothesis. -/
theorem cf9Pointed_original_component31 {K : Type} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (W : (b m : ℕ) → Top b m → k)
    (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = W b m s)
    (o : Weight.Labels I) (P : Palette k I) (a : Weight.Key I) (l : List (Weight.Key I))
    (w : List (E P)) (y : E P) :
    cf9PointedRead31 W o P w y
      (DirectSum.lof k ℕ (fun r => Grid.Sym.Power.Inv k I (r+1)) l.length
        (polarized k (a::l).get)) =
      (Unsuspend.component A o P (a::l) w) y := by
  rw [cf9PointedRead31, DirectSum.toModule_lof]
  change (Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) (l.length+1)
    (polarized k (a::l).get) w) y = _
  have ne : a::l ≠ [] := by simp
  rw [Grid.Sym.Power.evaluate_fixed, cf9PhysicalBasisRows_read31,
    component_eq_fixed_frame_moments31 A W hm o P (a::l), if_neg ne]
  simp only [List.length_cons]

/-- The actual finite source expansion is faithful. For physical polynomial
coordinates choose a finite support in j.r+eta j.s ≥ 0; no basis completion
or bare-ξ substitution is used. This identity itself holds on the larger chart. -/
theorem cf9Ordinary_finiteRead31 {κ J : Type} [Field κ] [CharZero κ] [Fintype J] [DecidableEq J]
    (o : Weight.Labels J) (c : Weight.Key J →₀ κ) (t : Weight.Key J) :
    Weight.entry (rise t (Weight.eta t.s)) (Finsupp.linearCombination κ
      (Grid.CFSource.ordinary κ o) c) = c t := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  by_cases ht : t ∈ c.support
  · rw [Finset.sum_eq_single_of_mem t ht]
    · rw [map_smul, Grid.CFSource.read_ordinary, if_pos rfl, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, Grid.CFSource.read_ordinary, if_neg (Ne.symm hj), smul_zero]
  · have hzero : c t = 0 := by
      by_contra ne
      exact ht (Finsupp.mem_support_iff.mpr ne)
    rw [hzero]
    apply Finset.sum_eq_zero
    intro j hj
    have ne : t ≠ j := by rintro rfl; exact ht hj
    rw [map_smul, Grid.CFSource.read_ordinary, if_neg ne, smul_zero]

#print axioms cf9PhysicalBasisRows_read31
#print axioms cf9Pointed_lof_norm31
#print axioms cf9Pointed_original_component31
#print axioms cf9Ordinary_finiteRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end
