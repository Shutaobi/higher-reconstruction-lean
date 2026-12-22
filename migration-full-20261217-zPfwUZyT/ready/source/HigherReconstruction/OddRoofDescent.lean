import HigherReconstruction.OddRoofInterval
import HigherReconstruction.OddRoofDiagram

/-! Alternate proof route at graph endpoints, NOT a proof of the full
odd Laurent Taylor extension. The only external statement used in
the final theorem is the injectivity-on-π₀ consequence of the stated DR
theorem, instantiated on strictly filtered morphisms. The interval model,
its endpoints, the three complete DGLAs and all local hypotheses have
been built independently. No global axiom or instance is declared. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}
variable [CharZero k]

/-- ArXiv:1407.6735v2, Thm 1.1 / Thm 2.2 after shift (Remark 2.3),
restricted to strict maps between the concrete complete filtered
DGLAs here, only the injective-on-components direction. -/
def DRComponentInput (k I : Type*) [Field k] [Fintype I] [DecidableEq I] [CharZero k] : Prop :=
  ∀ (T : Palette k I) (i j : Side) (M : ℤ) (R : Module.End k (Arrays T)),
    DRData T i j M R → ∀ f g : Arrays T, MC T i M f → MC T i M g →
      Joined T j M (R f) (R g) → Joined T i M f g

theorem through_fixed (dr : DRComponentInput k I)
    (hf : MC P .fixed M f) (ht : MC P .fixed M t) (h : Joined P .odd M f t) :
    Joined P .even M (restrict P f) (restrict P t) := by
  have fixed := dr P .fixed .odd M LinearMap.id (inclusion_DR P M) f t hf ht h
  exact map_joined P (literal_DR P M) fixed

theorem graph_components (dr : DRComponentInput k I) (N T : Graph.Network P)
    (large : 3*((Fintype.card I:ℤ)+1) < M)
    (s : ParitySquare P N) (u : ParitySquare P T)
    (h : Joined P .odd M (oddPoint P N) (oddPoint P T)) :
    Joined P .even M (evenPoint P N) (evenPoint P T) := by
  have e := through_fixed P dr (diagram P N large s).1 (diagram P T large u).1 h
  rwa [endpoint_restrict,endpoint_restrict] at e

theorem graph_from_path (dr : DRComponentInput k I) (N T : Graph.Network P)
    (large : 3*((Fintype.card I:ℤ)+1) < M)
    (s : ParitySquare P N) (u : ParitySquare P T)
    (h : MCInterval P .odd M (oddPoint P N) (oddPoint P T) a₀ b₀) :
    Joined P .even M (evenPoint P N) (evenPoint P T) := by
  have x := (diagram P N large s).2.1
  have y := (diagram P T large u).2.1
  exact graph_components P dr N T large s u ⟨x,y,.rel _ _ ⟨x,y,_,_,h⟩⟩

#print axioms through_fixed
#print axioms graph_components
#print axioms graph_from_path
end Prism
end Taylor
end HigherReconstruction.OddRoof
