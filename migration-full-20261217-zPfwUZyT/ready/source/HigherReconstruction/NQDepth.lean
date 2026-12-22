import HigherReconstruction.GVKernel
import HigherReconstruction.GMSummand
import HigherReconstruction.IJOrder
import HigherReconstruction.MYOrder

/-!
# Exact hypothesis check for the cited support classification

The alternating free slices let us check depth for all literal
cokernels, even if the matrix factorization is not minimal.
The zero module is deliberately not claimed to possess a nonempty
regular sequence: it is retained separately as a CM object.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient.Recognition.Periodic
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}

theorem paired_weak (U : Frame F M) {l : List R} (r : Depth.Weak R l) :
    Depth.Weak M l ∧ Depth.Weak U.syz l := by
  induction l with
  | nil => exact ⟨trivial,trivial⟩
  | cons x l ih =>
    have rt : Depth.Weak R l := by rw [Depth.Weak] at r; exact r.1
    obtain ⟨hm,hs⟩ := ih rt
    exact ⟨Depth.step U.dual.right x l hs (Depth.free _ r),
      Depth.step U.cover x l hm (Depth.free _ r)⟩

theorem paired_cm (U : Frame F M) [IsLocalRing R] [Module.Finite R M]
    {d : ℕ} (r : Depth.AtLeast R R d) :
    Subsingleton M ∨ Depth.AtLeast R M d := by
  obtain ⟨l,hl,mx,reg⟩ := r
  rcases subsingleton_or_nontrivial M with hz | hn
  · exact Or.inl hz
  · exact Or.inr ⟨l,hl,mx,Depth.Trace.regular_of_weak mx (U.paired_weak reg.1).1⟩

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open Characteristic.K.HExt.Polar
open Periodic FiniteQuotient FiniteQuotient.Recognition.Periodic DiagonalRight
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]

theorem Order.base_depth [IsDomain R] [IsNoetherianRing R]
    {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (A : Order k R M) : Depth.AtLeast R R 3 := by
  obtain ⟨l,h,mx,t⟩ := A.mcm
  have w := Depth.Trace.retract (LinearMap.inl R R M) (LinearMap.fst R R M) rfl l t.1
  exact ⟨l,h,mx,Depth.Trace.regular_of_weak mx w⟩

namespace OneCurve.Four.Models
variable (E : Equation k I R)
  (Y : Cat.World.{0,1} k)
  (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)

local notation "P₀" => BRTV.Fibre.ofEquiv E.coords

def IsCM (U : (BRTV.free E.F).Obj) : Prop :=
  Subsingleton ((P₀).cokernel U).M ∨ Depth.AtLeast R ((P₀).cokernel U).M 3

theorem original_cm (d : Depth.AtLeast R R 3) (V : (BRTV.free E.F).Obj) :
    IsCM E V := by
  letI := ambientAlgebra E
  letI : Module R (Fold.cok V) := modR (hyp E) V
  letI : Module.Finite R (Fold.cok V) := finR (hyp E) V
  letI : IsScalarTower (MvPowerSeries I k) R (Fold.cok V) :=
    IsScalarTower.of_algebraMap_smul (act_eq (hyp E) (Fold.killed V))
  exact (originalFrame (hyp E) V).paired_cm d

/-- Only the MCM single-generator instance of Takahashi 6.6. -/
def Classification : Prop :=
  ∀ U V : (BRTV.free E.F).Obj, IsCM E U → IsCM E V →
    (Y.G.thickOf (Γ (((P₀).cokernel U).M)) (Γ (((P₀).cokernel V).M)) ↔
    Support.nonfree R ((P₀).cokernel V).M ⊆ Support.nonfree R ((P₀).cokernel U).M)

theorem order_of_cm (d : Depth.AtLeast R R 3) (t : Classification E Y Γ) :
    SupportOrder E Y Γ :=
  fun U V => t U V (original_cm E d U) (original_cm E d V)

end OneCurve.Four.Models
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.paired_weak
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.paired_cm
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.base_depth
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.IsCM
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.original_cm
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.order_of_cm
