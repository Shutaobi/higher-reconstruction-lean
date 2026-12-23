import HigherReconstruction.HHAngularCFIntrinsic
import HigherReconstruction.PaperJoins.Sec031CFOriginalMatrixMomentRead

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.FormalDiagonalHessian HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic HigherReconstruction.BarTriangular HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
open HigherReconstruction.BarCoderivation MvPolynomial PolyComparison
namespace Stokes.Configuration.Cross.Matrix.Intrinsic
open Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def measuredAtMass31 (mass : (b m : ℕ) → Top b m → k) (o : Weight.Labels I) (P : Palette k I) : Grid.Table P :=
  fun js => if js = [] then Unsuspend.μ P else fixedMomentRows31 mass o P js

/-- Equation (7) on one active coordinate of the real ordered (9), at polynomial inputs.
The transfer theorem is algebraic; this is a literature input only for the actual physical masses. -/
def PhysicalPolynomial7OnMoments31 (mass : (b m : ℕ) → Top b m → k) (o : Weight.Labels I) (P : Palette k I) : Prop :=
  let R := measuredAtMass31 mass o P
  ∀ {n : ℕ}, 0 < n → ∀ X : Fin n → Weight.Key I, (∀ i, 0 ≤ (X i).r) →
    ∀ w : List (E P), (∀ x ∈ w, 0 ≤ x.2) → ∀ y : E P,
      ((targetRead R n (polarized k X) w) y ≠ 0 ∨ (sourceRead R o n (polarized k X) w) y ≠ 0) →
      (targetRead R n (polarized k X) w) y = (sourceRead R o n (polarized k X) w) y

theorem propositionA5_of_physical7OnMoments31 {K : Type} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (mass : (b m : ℕ) → Top b m → k)
    (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = mass b m s)
    (o : Weight.Labels I) (P : Palette k I) (h7 : PhysicalPolynomial7OnMoments31 mass o P) :
    Unsuspend.PropositionA5 A o P := by
  let L : SlotOrders := fun _ _ => frame
  let R := measuredAtMass31 mass o P
  have hI : Seven R o := by
    intro n hn z hz w hw
    let ρ := (LinearMap.proj w : Arrays P →ₗ[k] Letters k (E P))
    refine (on_tensors (fun j => 0 ≤ j.r) (ρ.comp (targetRead R n)) (ρ.comp (sourceRead R o n))).mp ?_ z hz
    intro X hx
    change targetRead R n (polarized k X) w = sourceRead R o n (polarized k X) w
    apply Finsupp.ext
    intro y
    by_cases ht : (targetRead R n (polarized k X) w) y = 0
    · by_cases hs : (sourceRead R o n (polarized k X) w) y = 0
      · exact ht.trans hs.symm
      · exact h7 hn X hx w hw y (Or.inr hs)
    · exact h7 hn X hx w hw y (Or.inl ht)
  have he : measured A o P L = R := by
    change measured A o P L = measuredAtMass31 mass o P
    have hmass : mass = fun b m (s : Top b m) => (A.volumes b m).weight (frame s) :=
      funext fun b => funext fun m => funext fun s => (hm b m s).symm
    have heval : measured A o P L =
        measuredAtMass31 (fun b m (s : Top b m) => (A.volumes b m).weight (frame s)) o P := by
      funext js
      cases js <;> rfl
    exact heval.trans (congrArg (fun M => measuredAtMass31 M o P) hmass.symm)
  have ord : Orders L := fun _ _ => edges_frame
  have rows : Grid.Sym.average R = Unsuspend.component A o P := by
    rw [← he, mean A o P L, matrixComponent_eq A o P ord]
  change Unsuspend.Seven (Grid.CFSource.B o k) (Unsuspend.component A o P)
  rw [← rows]
  intro n hn j hj w hw
  exact (polarization R o).mp (by
    intro m hm z hz v hv
    exact @hI m hm z hz v hv) (n := n) hn j hj w hw
#print axioms propositionA5_of_physical7OnMoments31
end Stokes.Configuration.Cross.Matrix.Intrinsic
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
