import HigherReconstruction.HHAngularCFMatrixFormula
import HigherReconstruction.PaperJoins.Sec031CFActualGlobalChartFromFinitePhysicalRelations

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

open PolyComparison
namespace Stokes
open Finset
namespace Configuration
namespace Cross
namespace Matrix
open Grid.CFSource Grid.Sym.Power

/-- Exactly the raw native matrix rows, with the scalar in graph9 replaced by
the physical mass of this same frame. The nullary Taylor component is dealt
with separately below; the raw row at the empty source is zero. -/
def fixedMomentRows31 {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    (mass : (b m : ℕ) → Top b m → k) (o : Weight.Labels I) (P : Palette k I) : Grid.Table P
  | [] => 0
  | a::l => fun ws => P.basic.repr (∑ s : Top l.length ws.length,
      (mass l.length ws.length s * Weight.χ k (sign9 (b:=l.length) (a::l).get ws.length)) •
        finish (Relabel.project o) (iterate o (frame s) (degrees (a::l).get ws.get)
          (reverseSlots l.length ws.length) (start o P (a::l).get ws.get)))

theorem component_eq_fixed_frame_moments31 {K k I : Type} [Field K] [LinearOrder K]
    [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    (A : Star.Analytic K k) (mass : (b m : ℕ) → Top b m → k)
    (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = mass b m s)
    (o : Weight.Labels I) (P : Palette k I) (js : List (Weight.Key I)) :
    Unsuspend.component A o P js =
      if js = [] then Unsuspend.μ P else (js.length.factorial:k)⁻¹ •
        rowMap (fixedMomentRows31 mass o P) js.length (polarized k js.get).val := by
  let L : SlotOrders := fun _ _ => frame
  have hL : Orders L := fun _ _ => edges_frame
  have hR : matrixRows A o P L = fixedMomentRows31 mass o P := by
    funext xs ws
    cases xs with
    | nil => rfl
    | cons a l =>
      change P.basic.repr (∑ s : Top l.length ws.length,
        graph9 A o P (b:=l.length) (a::l).get ws.get (frame s)) = _
      simp only [graph9,hm,fixedMomentRows31]
  rw [← matrixComponent_eq A o P hL, matrixComponent, hR]

/-- One A, chosen before all algebraic labels, palettes and words. In the
real application mass is the fixed physical normalized CF family, not an
additional choice made after choosing A. This only identifies rows, not (7). -/
theorem scalar_moments_supply_actual_component31 {K : Type} [Field K] [LinearOrder K] [CharZero K]
    (pos : (0:K) < 1) (τ : K) (hτ : τ ≠ 0) (mass : (b m : ℕ) → Top b m → K)
    (rel : ∀ b m c, NativeMomentSingleDonor31.rows K b m c = 0 →
      NativeMomentSingleDonor31.masses τ (mass b m) c = 0) :
    ∃ A : Star.Analytic K K, A.τ = τ ∧ A.scalar = RingHom.id K ∧
      (∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = mass b m s) ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (o : Weight.Labels I) (P : Palette K I)
        (js : List (Weight.Key I)), Unsuspend.component A o P js =
        if js = [] then Unsuspend.μ P else (js.length.factorial:K)⁻¹ •
          rowMap (fixedMomentRows31 mass o P) js.length (polarized K js.get).val := by
  obtain ⟨A,hp,hscalar,_,hw⟩ := NativeMomentSingleDonor31.actual_global_chart31 pos τ hτ mass rel
  exact ⟨A,hp,hscalar,hw,fun _ _ _ o P js => component_eq_fixed_frame_moments31 A mass hw o P js⟩

#print axioms component_eq_fixed_frame_moments31
#print axioms scalar_moments_supply_actual_component31
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
