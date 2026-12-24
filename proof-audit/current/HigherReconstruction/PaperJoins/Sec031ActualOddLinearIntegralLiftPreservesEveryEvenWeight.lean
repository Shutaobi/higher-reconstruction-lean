import HigherReconstruction.PaperJoins.Sec031TruePBWLinearLiftKeepsOriginalExteriorAndDoublesFourierShift
import HigherReconstruction.PaperJoins.Sec031TrueOddGraphExtensionAsLinearOperatorAndAffirmedKoszulSymmetry
import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.OddRoofSymPolynomial
import HigherReconstruction.HHAngularCFApplication
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 800000

private theorem true_internal_odd_minus_exterior31 (P : Palette k I) (z : E P) :
    Taylor.internal P true z=Taylor.exterior P z+z.2 := by
  unfold Taylor.internal Taylor.exterior HigherReconstruction.Characteristic.Unfold.wt Palette.g
  dsimp only [step]
  omega

private theorem true_internal_even_minus_exterior31 (P : Palette k I) (z : E P) :
    Taylor.internal P false z=Taylor.exterior P z+2*z.2 := by
  unfold Taylor.internal Taylor.exterior HigherReconstruction.Characteristic.Unfold.wt Palette.g
  dsimp only [step]
  omega

private theorem true_even_ground_degree31 (P : Palette k I) (w : List (E P)) :
    degree (Taylor.internal P false) w=degree (Taylor.exterior P) w+2*(w.map Prod.snd).sum := by
  induction w with
  | nil => simp [degree]
  | cons a w ih =>
    have one := true_internal_even_minus_exterior31 P a
    simp only [degree,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Both genuine gradings and the original word arity match individually.
Thus this is stronger than a coincidental bound for one chosen width. -/
theorem raw_same_original_filtration_indices31 (P : Palette k I) (v w : List (E P)) (a z : E P)
    (same : v.map Prod.fst=w.map Prod.fst) (label : a.1=z.1)
    (charge : z.2-(w.map Prod.snd).sum=2*(a.2-(v.map Prod.snd).sum)) :
    w.length=v.length ∧ Taylor.changeInt P true w z=Taylor.changeInt P false v a ∧
    Taylor.changeExt P w z=Taylor.changeExt P v a := by
  have wl : v.length=w.length := by simpa only [List.length_map] using congrArg List.length same
  have ex : degree (Taylor.exterior P) v=degree (Taylor.exterior P) w := by
    have h := congrArg (fun l : List P.S=>(l.map (fun b:P.S=>(P.size b:ℤ))).sum) same
    simpa only [degree,Taylor.exterior,List.map_map,Function.comp_def] using h
  have ea : Taylor.exterior P a=Taylor.exterior P z := congrArg (fun b:P.S=>(P.size b:ℤ)) label
  have ev := true_even_ground_degree31 P v
  have od := q_degree P w
  change degree (Taylor.internal P true) w = degree (Taylor.exterior P) w+(w.map Prod.snd).sum at od
  have oe := true_internal_odd_minus_exterior31 P z
  have ee := true_internal_even_minus_exterior31 P a
  unfold Taylor.changeInt Taylor.changeExt
  exact ⟨wl.symm,by omega,by omega⟩

theorem actualLinearPBWLiftPreservesEveryGradingAndEveryConcreteWeight31
    (P : Palette k I) (n : ℕ) (u : Arrays P) :
    (∀p, HigherReconstruction.Characteristic.ArrayGraded (wt false P.g) p u →
      HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) p (originalOddIntegralExtensionL31 P n u)) ∧
    (∀M s, Taylor.Filtered P M s false u → Taylor.Filtered P M s true (originalOddIntegralExtensionL31 P n u)) := by
  constructor
  · intro p hu w z hz
    obtain ⟨v,a,ha,ew,la,ch⟩:=original_arity_linear_lift_every_support_has_an_actual_witness31 P n u w z hz
    obtain ⟨len,di,_⟩ := raw_same_original_filtration_indices31 P v w a z ew la ch
    have eq := change_of_grade P hu ha
    have odd : Taylor.changeInt P true w z=p+1-(w.length:ℤ) := by rw [di,len,eq]
    rw [Taylor.changeInt,sum_internal,Taylor.internal] at odd
    omega
  · intro M s hu w z hz
    obtain ⟨v,a,ha,ew,la,ch⟩:=original_arity_linear_lift_every_support_has_an_actual_witness31 P n u w z hz
    obtain ⟨_,di,de⟩ := raw_same_original_filtration_indices31 P v w a z ew la ch
    have w' : Taylor.weight P M true w z=Taylor.weight P M false v a := by
      rw [Taylor.weight,Taylor.weight,di,de]
    rw [w']
    exact hu v a ha

#print axioms raw_same_original_filtration_indices31
#print axioms actualLinearPBWLiftPreservesEveryGradingAndEveryConcreteWeight31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
