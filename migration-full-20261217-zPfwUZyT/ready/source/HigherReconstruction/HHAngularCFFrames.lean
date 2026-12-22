import HigherReconstruction.HHAngularCFAnti

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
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
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

namespace OrderingSign
variable (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e f : Slot b m) (v : Vertex b m)

variable (P : Palette k I) (o : Weight.Labels I) (j : Fin (b+1) → Key I)
  (w : Fin m → E P) [LinearOrder K] (A : Star.Analytic K k)

def framed (μ : Measure K k b m) : Exterior k I :=
  ∑ c : Colour b m I, if binds G c (profile j) then Cubic.tensor P o j w μ G c else 0

theorem framed_pull (π : Equiv.Perm (Slot b m)) :
    framed (Cubic.pull G π) P o j w (A.volumes b m) =
    framed G P o j w (A.volumes b m) := by
  let E : Equiv.Perm (Colour b m I) :=
    ⟨fun c => c ∘ π,fun c => c ∘ π.symm,by intro c;ext;simp,by intro c;ext;simp⟩
  rw [framed,framed,← Equiv.sum_comp E]
  apply sum_congr rfl
  intro c _
  change (if binds _ (c ∘ π) _ then Cubic.tensor _ _ _ _ _ _ (c ∘ π) else 0) = _
  rw [binding_pull]
  split
  · rename_i h;exact tensor_pull G c P o j w A h π
  rfl

theorem realize : ∃ π, Cubic.pull (frame (edges G)) π = G := by
  obtain ⟨s,⟨π,a,b⟩,_⟩ := represented G
  have e : Cubic.pull (frame s) π = G := by
    have u : (Cubic.pull (frame s) π).src = G.src := funext a
    have t : (Cubic.pull (frame s) π).dst = G.dst := funext b
    suffices ∀ H : Graph _ _, H.src = G.src → H.dst = G.dst → H = G from this _ u t
    intro H
    cases H;cases G
    simp
    exact fun a b => ⟨a,b⟩
  have t := congrArg edges e
  rw [Cubic.edges_pull,edges_frame] at t
  exact ⟨π,t ▸ e⟩

theorem framed_eq :
    framed G P o j w (A.volumes b m) =
    framed (frame (edges G)) P o j w (A.volumes b m) := by
  obtain ⟨π,e⟩ := realize G
  conv_lhs => rw [← e]
  exact framed_pull _ _ _ _ _ _ _

theorem sum_framed (μ : Measure K k b m) :
    integral P o j w μ = ∑ s : Top b m, framed (frame s) P o j w μ := by
  let q := fun t : Top b m × Colour b m I => binds (frame t.1) t.2 (profile j)
  let f := fun t : Top b m × Colour b m I =>
    if q t then Cubic.tensor P o j w μ (frame t.1) t.2 else 0
  have e : (∑ t,f t) = ∑ s : Top b m,framed (frame s) P o j w μ := Fintype.sum_prod_type f
  rw [← e,← Fintype.sum_subtype_add_sum_subtype q f]
  have h : (∑ t : {t // ¬ q t}, f t.val) = 0 :=
    sum_eq_zero (fun t _ => if_neg t.property)
  rw [h,add_zero,integral]
  apply sum_congr rfl
  intro t _
  exact (if_pos t.property).symm

#print axioms framed_pull
#print axioms realize
#print axioms framed_eq
#print axioms sum_framed
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
