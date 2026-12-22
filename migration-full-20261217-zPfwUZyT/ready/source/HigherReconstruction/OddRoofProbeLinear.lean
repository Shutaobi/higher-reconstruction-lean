import HigherReconstruction.OddRoofProbeBlocks
/-! Exact slot linearity. Only the extension constructed from the
table needs the stronger unrestricted statement below. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Probe
open scoped Classical
variable {n : ℕ} {p d : Fin n → ℤ} {s : Finset (Fin n)}
    {x : Fin n → LP k I} {i : Fin n} {r b : ℤ} {u v : Word k I}
def Linear (F : LP k I → Arrays P) : Prop := ∃ f : LP k I →ₗ[k] Arrays P, ∀ a, F a = f a

variable {F H : LP k I → Arrays P}

theorem zero : Linear (fun _ : LP k I => (0 : Arrays P)) := ⟨0,fun _ => rfl⟩

theorem Linear.plus (h : Linear F) (e : Linear H) :
    Linear (fun a => F a + H a) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := e
  exact ⟨f+g,fun a => by dsimp only; rw [hf,hg];rfl⟩

theorem Linear.minus (h : Linear F) (e : Linear H) :
    Linear (fun a => F a - H a) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := e
  exact ⟨f-g,fun a => by dsimp only; rw [hf,hg];rfl⟩

theorem Linear.scale (h : Linear F) (c : k) : Linear (fun a => c • F a) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨c • f,fun a => by dsimp only; rw [hf];rfl⟩

theorem sum {A : Type} (s : Finset A) (Z : A → LP k I → Arrays P)
    (h : ∀ i, Linear (Z i)) : Linear (fun a => ∑ i ∈ s, Z i a) := by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i,fun a => by simp only [LinearMap.sum_apply,hf]⟩

theorem Linear.post (h : Linear F) (M : Arrays P →ₗ[k] Arrays P) :
    Linear (fun a => M (F a)) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨M.comp f,fun a => by dsimp only; rw [hf];rfl⟩

theorem Linear.pre (h : Linear F) (M : LP k I →ₗ[k] LP k I) :
    Linear (fun a => F (M a)) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.comp M,fun a => hf (M a)⟩

theorem Linear.add (h : Linear F) (a b : LP k I) : F (a+b) = F a + F b := by
  obtain ⟨f,hf⟩ := h
  rw [hf,hf,hf,map_add]

theorem Linear.smul (h : Linear F) (c : k) (a : LP k I) : F (c • a) = c • F a := by
  obtain ⟨f,hf⟩ := h
  rw [hf,hf,map_smul]

def Whole (T : Series P W) : Prop :=
  ∀ (u v : Word k I) (p : ℤ), Linear (fun a => T.U (u++(p,a)::v))

theorem whole (hw : 1 < W) {R : Grid.Table P} (g : Grid.Certified W R) :
    Whole (Grid.series hw g) := by
  intro u v p
  exact ⟨{ toFun a := Grid.extend hw R (u++(p,a)::v)
           map_add' := Grid.extend_add hw R u v p
           map_smul' := Grid.extend_scale hw R u v p },fun _ => rfl⟩

#print axioms Linear.post
#print axioms Linear.pre
#print axioms sum
#print axioms whole
end Probe
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
