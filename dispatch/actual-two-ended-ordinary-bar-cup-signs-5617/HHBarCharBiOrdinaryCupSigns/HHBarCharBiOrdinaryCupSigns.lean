import HigherReconstruction.HHBarCharBiCochainDefect

/-! The ordinary (not the suspended) convolution sign on the same
algebraic bar. The characteristic comparison differential is the
usual twisted convolution differential with precisely the shift sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}

theorem corestrict_signOp (g : A → ℤ) (n : ℤ) :
    (corestrict (k:=k) (A:=A)).comp (signOp g n) =
      koszulSign k n • ((θ g n).comp corestrict) := by
  apply LinearMap.ext
  intro w
  have e := congrArg (θ g 1) (LinearMap.congr_fun (charge (k:=k) g n) w)
  change θ g 1 (θ g 1 (corestrict (signOp g n w))) =
    θ g 1 (koszulSign k n • θ g (n+1) (corestrict w)) at e
  rw [theta_twice,map_smul,← theta_add] at e
  rw [show 1+(n+1)=n+(1+1) by omega,theta_add g n (1+1),theta_add g 1 1,theta_twice] at e
  exact e

theorem signOp_at_one (g : A → ℤ) : signOp (k:=k) g 1 = parity g := by
  rw [signOp,show (fun a => (1:ℤ)*g a) = g from funext (fun a => one_mul (g a))]

def algebraicCup (D : RawDG k g) (m : ℤ) (f h : Co k A) : Co k A :=
  conv D (f.comp (signOp g m)) h

theorem algebraicCup_cochain_diff (D : RawDG k g) {z : Op k A}
    (hz : Form g p z) (w : V k A) :
    D.d (algebraicSymbol z w) -
      koszulSign k (p+1) • algebraicSymbol z (D.b w) -
      algebraicCup D (p+1) corestrict (algebraicSymbol z) w +
      koszulSign k (p+1) • algebraicCup D 1 (algebraicSymbol z) corestrict w =
        -algebraicSymbol (D.bar.diff p z) w := by
  have hs : (θ g 1).comp (algebraicSymbol z) =
      koszulSign k (p+1) • ((algebraicSymbol z).comp (signOp g 1)) := by
    apply LinearMap.ext
    intro w
    simpa only [LinearMap.comp_apply,LinearMap.smul_apply,signOp_at_one]
      using algebraicSymbol_sign hz w
  rw [algebraicTwoFacesDefect D hz]
  simp only [algebraicCup,corestrict_signOp,hs,conv_scale,LinearMap.smul_apply]
  abel

#print axioms corestrict_signOp
#print axioms signOp_at_one
#print axioms algebraicCup_cochain_diff
end HigherReconstruction.Characteristic.DiagonalBar
