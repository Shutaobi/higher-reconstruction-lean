import HigherReconstruction.GXChar
import HigherReconstruction.GXConstant

/-!
# The augmentation at each primitive vertex as a character of the actual H⁰ algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

open Ordinary Jacobi

namespace Gamma
variable {q} [Fintype J] {W : Series k J} (G : Gamma q W)

def ambientValue : G.dg.T →ₗ[k] ((gamma q).Path → k) := (span G.gr).subtype

def functional (i : I) : Coh.Z G.dg →ₗ[k] k :=
  (LinearMap.proj (stationary q i)).comp (G.ambientValue.comp (Coh.Z G.dg).subtype)

theorem functional_ideal (i : I) : Coh.B G.dg ≤ LinearMap.ker (G.functional i) := by
  intro x hx
  obtain ⟨u,hu,he⟩ := (Coh.bd_iff G.dg x).mp hx
  change G.ambientValue x.val (stationary q i) = 0
  rw [he]
  exact G.d_empty (G.ambientValue u) i

theorem functional_product (i : I) (x y : Coh.Z G.dg) :
    G.functional i ((Coh.cycles G.dg).mul x y) = G.functional i x * G.functional i y := by
  change G.ambient.mul (G.ambientValue x.val) (G.ambientValue y.val) (stationary q i) = _
  rw [G.product,convolution_empty]
  rfl

theorem functional_one (i : I) : G.functional i (Coh.cycles G.dg).one = 1 :=
  (G.one (stationary q i)).trans (if_pos rfl)

def epsilon (i : I) : (Coh.algebra G.dg).carrier.T →ₐ[k] k :=
  Bilin.character (Coh.two G.dg) (G.functional i) (G.functional_one i)
    (G.functional_product i) (G.functional_ideal i)

theorem epsilon_mk (i : I) (x : Coh.Z G.dg) :
    G.epsilon i (Coh.classOf G.dg x) = G.ambientValue x.val (stationary q i) := rfl

def vertexCycle (i : I) : Coh.Z G.dg := by
  have hg : monomial (gamma q) k i [] ∈ G.gr.C 0 := G.single_grade i []
  let x : span G.gr := ⟨_,contains G.gr 0 hg⟩
  exact Coh.cycle G.dg x hg

def vertex (i : I) : (Coh.algebra G.dg).carrier.T :=
  Coh.classOf G.dg (G.vertexCycle i)

theorem evaluate_vertex (i j : I) : G.epsilon i (G.vertex j) = if i=j then 1 else 0 := by
  change monomial (gamma q) k j [] (stationary q i) = _
  simp [monomial,stationary]

#print axioms epsilon
#print axioms evaluate_vertex
end Gamma
end HigherReconstruction.PCDual.GZ
