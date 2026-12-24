import HigherReconstruction.PaperJoins.Sec031ActualWholeCF7BothSidesInOneOriginalFourierFibre
import HigherReconstruction.PaperJoins.Sec031OriginalAllLaurentSourceCFSevenOnDoubledWords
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






/-- Infinite original doubled-word anchors detect a k-polynomial on the
HALF-period parameters; there need be no degree bound for this uniqueness step. -/
private theorem original_polynomial_values_every_half_from_doubled31 {J : Type}
    {p q : MvPolynomial J k} (h : ∀a:J→ℕ,MvPolynomial.eval (fun i=>(a i:k)) p =
         MvPolynomial.eval (fun i=>(a i:k)) q) :
    p=q := by
  apply sub_eq_zero.mp
  apply HigherReconstruction.ContactFormal.HKR.CF.Laurent.nat_grid
  intro z
  simpa only [HigherReconstruction.ContactFormal.HKR.CF.Laurent.atZ,Int.cast_natCast,map_sub,sub_eq_zero] using h z

/-- Actual Eq. (7) over arbitrary original mixed integral powers from
two independent regularity proofs of its two sides. No mixed Stokes
identity or odd extension is an input, and the A.5 dependency is only
on the original polynomial/even source. -/
theorem original_entire_CF7_at_mixed_words_from_two_polynomial_rows31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (cf : Unsuspend.PropositionA5 A o P)
    {n m : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) (x : Fin m→P.S)
    (post : ∀a:P.S,∃p:MvPolynomial (Fin m) k,∀b:Fin m→ℤ,
      normalReadClifford31 P.g (actual_odd_post_seven31 A o P X)
        (List.ofFn fun i=>(x i,b i)) a = MvPolynomial.eval (fun i=>(b i:k)/2) p)
    (pre : ∀a:P.S,∃p:MvPolynomial (Fin m) k,∀b:Fin m→ℤ,
      normalReadClifford31 P.g (Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X)
        (List.ofFn fun i=>(x i,b i)) a = MvPolynomial.eval (fun i=>(b i:k)/2) p)
    (b : Fin m→ℤ) :
    actual_odd_post_seven31 A o P X (List.ofFn fun i=>(x i,b i)) =
     Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X (List.ofFn fun i=>(x i,b i)) := by
  apply (original_CF7_full_iff_normalized_at_same_actual_word31 A o P X _).mpr
  ext a
  obtain ⟨p,hp⟩ := post a
  obtain ⟨q,hq⟩ := pre a
  have same : p=q := by
    apply original_polynomial_values_every_half_from_doubled31
    intro z
    let v : Fin m → ℤ := fun i=>2*(z i:ℤ)
    have half : (fun i : Fin m=>(v i:k)/2)=(fun i=>(z i:k)) := by
      funext i
      change ((2*(z i:ℤ):ℤ):k)/2=(z i:k)
      push_cast
      ring
    have words : (List.ofFn fun i : Fin m=>(x i,(z i:ℤ))).map twice =
        List.ofFn fun i=>(x i,v i) := by
      rw [←List.ofFn_comp' (fun i:Fin m=>(x i,(z i:ℤ))) twice]
      rfl
    have grid := original_odd_CF7_on_all_doubled_ground_all_Laurent_sources31
      A o P cf hn X (List.ofFn fun i:Fin m=>(x i,(z i:ℤ)))
    rw [words] at grid
    have obs:= (original_CF7_full_iff_normalized_at_same_actual_word31 A o P X _).mp grid
    have values:=congrArg (fun y:P.S→₀ k=>y a) obs
    have left := hp v
    have right := hq v
    rw [half] at left right
    exact left.symm.trans (values.trans right)
  rw [hp,hq,same]

#print axioms original_entire_CF7_at_mixed_words_from_two_polynomial_rows31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
