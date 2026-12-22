import HigherReconstruction.DiagonalAngularFaceParametric
import HigherReconstruction.BarDesuspension

/-! Literal signed Eq.(8)/(10) in CF Appendix A.8, printed p.29:
geometric Type-(a) orientation, moving the exterior source block
past the interior τ factors, and the two Eq.(9) signs versus the
Gerstenhaber insertion sign. Degrees are the printed (unshifted)
|γ'| and |γ''|. The common residual sign is (−1)^(|γ|m). -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus
open HigherReconstruction.BarCoderivation
open scoped Classical
universe z
variable {k : Type z} [Field k]
set_option maxHeartbeats 1380000

def cfPrintedA8S2BoundaryExp31 (l a b p q : ℤ) : ℤ :=
  (l*p+l+p) + b*p + (-(a-1)*p -(b-1)*q)

def cfPrintedA8S2BraceExp31 (l a b p q : ℤ) : ℤ :=
  (b-1)+(a-1)*(q-1)+(p-1)*l

theorem cfPrintedA8S2Exponent_difference31 (l a b p q : ℤ) :
    cfPrintedA8S2BoundaryExp31 l a b p q - cfPrintedA8S2BraceExp31 l a b p q =
      (a+b)*(p+q-1) + 2*(l+p*(1-a)+q*(1-a-b)+a) := by
  unfold cfPrintedA8S2BoundaryExp31 cfPrintedA8S2BraceExp31
  ring

theorem cfPrintedA8S2Sign_recombine31 (l a b p q m : ℤ) (h : p+q=m+1) :
    koszulSign k (cfPrintedA8S2BoundaryExp31 l a b p q) =
      koszulSign k ((a+b)*m) * koszulSign k (cfPrintedA8S2BraceExp31 l a b p q) := by
  have hm : p+q-1=m := by omega
  have he := cfPrintedA8S2Exponent_difference31 l a b p q
  rw [hm] at he
  have e : cfPrintedA8S2BoundaryExp31 l a b p q =
      ((a+b)*m + cfPrintedA8S2BraceExp31 l a b p q) + 2*(l+p*(1-a)+q*(1-a-b)+a) := by
    linarith only [he]
  rw [e,BarDesuspension.sign_even,BarMarked.koszulSign_add]

theorem cfPrintedA8S2ActualFace_sign31 {n m : ℕ} {G : Codim n m} (F : ParametricFace.RealFace G)
    (a b : ℤ) :
    let p : ℤ := F.grounds.card
    let q : ℤ := (m-F.grounds.card+1 : ℕ)
    koszulSign k F.exponent * koszulSign k (b*p) * koszulSign k (-(a-1)*p-(b-1)*q) =
      koszulSign k ((a+b)*(m:ℤ)) *
        koszulSign k (cfPrintedA8S2BraceExp31 (F.before:ℤ) a b p q) := by
  dsimp only
  have hr : F.grounds.card ≤ m := by have h := F.prefix_bound; omega
  have h : (F.grounds.card:ℤ) + ((m-F.grounds.card+1 : ℕ):ℤ) = (m:ℤ)+1 := by omega
  rw [← BarMarked.koszulSign_add,← BarMarked.koszulSign_add]
  exact cfPrintedA8S2Sign_recombine31 (k:=k) (F.before:ℤ) a b (F.grounds.card:ℤ)
    ((m-F.grounds.card+1 : ℕ):ℤ) (m:ℤ) h

#print axioms cfPrintedA8S2Exponent_difference31
#print axioms cfPrintedA8S2Sign_recombine31
#print axioms cfPrintedA8S2ActualFace_sign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
