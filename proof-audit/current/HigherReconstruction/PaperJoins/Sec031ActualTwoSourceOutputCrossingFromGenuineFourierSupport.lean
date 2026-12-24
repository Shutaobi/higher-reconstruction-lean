import HigherReconstruction.PaperJoins.Sec031ActualOriginalOddFourierTagAllPositive

/-! At source arity exactly two the U₂-in-μ cut now has its actual
charge/exterior inputs to the previously verified general crossing
identity. This does NOT claim the polynomial Lagrange coefficients
can yet be substituted through the full inner sum. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

private theorem two_origin_shift31 {S : Type} (g : S → ℤ) (w : List (S×ℤ)) :
    origin (fun s => g s+1) w = origin g w+(w.length:ℤ) := by
  induction w with
  | nil => simp [origin,degree]
  | cons a r ih =>
    simp only [origin,degree,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at ih ⊢
    omega

/-- One literal insertion of the actual arity-two odd U₂ into any
ordinary target brace; no artificial Fourier, exterior or crossing
condition is introduced as a hypothesis. -/
theorem original_two_source_physical_cut_crossing31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (X : Fin 2 → Weight.Key I) (L Y R : List (E P)) (z : E P)
    (hz : z ∈ (physicalOddCF31 A o P (List.ofFn X) Y).support) :
    let c := (X 0).r + (X 1).r
    let q := Grid.index (List.ofFn X)
    let a := q-(Y.length:ℤ)+1-2*c
    let d := fun s => P.g s+1
    HigherReconstruction.Characteristic.Unfold.cross true d Y +
      HigherReconstruction.Characteristic.Unfold.cross true d ((L++[z])++R) +
      Unsuspend.bullet (wt true P.g) q L Y R =
    HigherReconstruction.Characteristic.Unfold.cross true d ((L++Y)++R) +
      Unsuspend.bullet P.g q (L.map Prod.fst) (Y.map Prod.fst) (R.map Prod.fst) +
      2*((a+c)*charge true L+c*origin d R) := by
  let c := (X 0).r + (X 1).r
  let q := Grid.index (List.ofFn X)
  let a := q-(Y.length:ℤ)+1-2*c
  let d := fun s => P.g s+1
  have fq := original_odd_all_physical_exact_Fourier_tag31 A o P (n:=2)
    (by decide) X Y z hz
  have rate : z.2 = charge true Y+2*c := by
    simpa only [c,charge,step,Fin.sum_univ_two,one_mul] using fq
  have gr := original_physical_odd_all_graded31 A o P (List.ofFn X) Y z hz
  rw [degree_wt] at gr
  simp only [wt,step,one_mul] at gr
  have ha : P.g z.1+1 = origin d Y+a := by
    change P.g z.1+1 = origin (fun s => P.g s+1) Y+a
    rw [two_origin_shift31]
    have g' : P.g z.1 + z.2 = origin P.g Y + charge true Y + q := by
      simpa only [q] using gr
    dsimp only [a]
    omega
  have hd : q-(Y.length:ℤ)+1 = a+2*c := by
    dsimp only [a]
    ring
  have e := originalOdd_QTwo_cut31 P.g L Y R z.1 a c q ha hd
  have same : (z.1,charge true Y+2*c) = z :=
    Prod.ext rfl rate.symm
  dsimp only at e
  simpa only [same] using e

#print axioms original_two_source_physical_cut_crossing31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
