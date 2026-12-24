import HigherReconstruction.PaperJoins.Sec031OriginalGroundConstantRowsLiftAsGenuineCliffordCross
import HigherReconstruction.PaperJoins.Sec031ActualOddLinearIntegralLiftPreservesEveryEvenWeight
import HigherReconstruction.PaperJoins.Sec031ActualCompletedOddTaylorWithFullRestrictionAndSourceKoszul
import HigherReconstruction.OddRoofFlowGraph
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

private theorem actual_angular_torus_twist31 {S:Type} (g:S→ℤ) (d:Bool) (w:List (S×ℤ)) :
    Unsuspend.twist (wt d g) w = Unsuspend.twist g (w.map Prod.fst) + step d*Unsuspend.twist Prod.snd w := by
  induction w with
  | nil => simp [Unsuspend.twist]
  | cons a w ih =>
    simp only [List.map_cons,Unsuspend.twist,List.length_map,wt,ih]
    ring

private theorem origin_plus_one_on_actual_word31 {S:Type} (g:S→ℤ) (w:List (S×ℤ)) :
    origin (fun t=>g t+1) w=origin g w+w.length := by
  induction w with
  | nil => simp [origin,degree]
  | cons a w ih =>
    change (g a.1+1)+origin (fun t=>g t+1) w=(g a.1+origin g w)+((w.length+1:ℕ):ℤ)
    rw [ih,Nat.cast_succ]
    ring

private theorem actual_angular_torus_cross31 {S:Type} (g:S→ℤ) (w:List (S×ℤ)) :
    HigherReconstruction.Characteristic.Unfold.cross true (fun t=>g t+1) w =
    HigherReconstruction.Characteristic.Unfold.cross true g w+Unsuspend.twist Prod.snd w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [HigherReconstruction.Characteristic.Unfold.cross,step,one_mul,Unsuspend.twist,ih,
      origin_plus_one_on_actual_word31]
    ring

private theorem genuine_even_period_suspension_twist_on_angular31 {S:Type} (g:S→ℤ) (w:List (S×ℤ)) :
    koszulSign k (Unsuspend.twist (wt false g) w)=koszulSign k (Unsuspend.twist g (w.map Prod.fst)) := by
  apply sign_congr
  rw [actual_angular_torus_twist31]
  change (_+2*_)%2=_%2
  omega

private theorem genuine_two_suspensions_leave_actual_cross31 (P:Palette k I) (w:List (E P)) :
    koszulSign k (Unsuspend.twist (wt true P.g) w) *
      Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun s:P.S=>(P.size s:ℤ)) w) *
      koszulSign k (Unsuspend.twist P.g (w.map Prod.fst)) =
      koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true P.g w) := by
  have eq (r:ℤ) : koszulSign k r=Weight.χ k r := rfl
  have gd : (fun s:P.S=>(P.size s:ℤ))=(fun s=>P.g s+1) := by
    funext s
    unfold Palette.g
    omega
  simp only [gd,eq,← Weight.sign_sum]
  apply Weight.sign_congr
  rw [actual_angular_torus_twist31,actual_angular_torus_cross31]
  change (_+1*_+(_+_)+_)%2=_%2
  omega

/-- Precisely homogeneous original angular operations are carried to their
true odd angular operations by the **same** conjugated half-grid operator on
every word, not merely by restriction or after choosing a homotopic map. -/
theorem genuineSignedArityLiftIsOddAngularOnAllWords31 [CharZero k]
    (P : Palette k I) (n : ℕ) (p : ℤ) (f : List P.S→P.S→₀k)
    (hf : Parity P.g P.g p f) :
    originalSignedArityLift31 P n (lift false P.g P.g p f)=lift true P.g P.g p f := by
  let v := lift false P.g P.g p f
  let h := Unsuspend.move (Unsuspend.susp P) v
  let c := fun w : List P.S => koszulSign k (Unsuspend.twist P.g w) • f w
  have hr (w : List (E P)) : forget (h w)=c (w.map Prod.fst) := by
    change forget (koszulSign k (Unsuspend.twist (wt false P.g) w) • lift false P.g P.g p f w)=_
    rw [map_smul,forget_lift,HigherReconstruction.Characteristic.Unfold.even_sign,one_smul,genuine_even_period_suspension_twist_on_angular31]
  have vgrade : ArrayGraded (wt false P.g) p v :=
    fun w b hb=>(hf.support false w b hb).1
  have hgrade := Unsuspend.shunt_graded (Unsuspend.susp P) p v vgrade
  have grade := Unsuspend.shunt_graded (wt true P.g) p (originalOddIntegralExtensionL31 P n h)
    ((actualLinearPBWLiftPreservesEveryGradingAndEveryConcreteWeight31 P n h).1 p hgrade)
  funext w
  change Unsuspend.move (wt true P.g) (originalOddIntegralExtensionL31 P n h) w=_
  apply forget_inj true P.g (degree (wt true P.g) w+p) (grade w) (fun b hb=>(hf.support true w b hb).1)
  change forget (koszulSign k _ • originalOddIntegralExtensionL31 P n h w)=_
  rw [map_smul,forget_lift,original_real_linear_lift_of_a_ground_constant_row31 P n h c hr]
  change koszulSign k _ • (Weight.χ k _ • (koszulSign k _ • f _))=koszulSign k _ • f _
  rw [smul_smul,smul_smul,genuine_two_suspensions_leave_actual_cross31]
#print axioms genuineSignedArityLiftIsOddAngularOnAllWords31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
