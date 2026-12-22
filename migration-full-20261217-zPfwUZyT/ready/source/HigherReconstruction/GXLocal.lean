import HigherReconstruction.GXEpsilon

/-!
# Locality of H⁰ forces exactly one vertex, including the empty-graph case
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

variable {A : Type u} [Ring A] [Algebra k A] [IsLocalRing A]
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)

include φ in
theorem populated : Nonempty I := by
  by_contra h
  have he : (Coh.cycles G.dg).one = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    exact (h ⟨p.start⟩).elim
  have hz : (1 : (Coh.algebra G.dg).carrier.T) = 0 :=
    (congrArg (Coh.classOf G.dg) he).trans (map_zero _)
  exact one_ne_zero ((map_one φ).symm.trans ((congrArg φ hz).trans (map_zero φ)))

include φ in
theorem single (i j : I) : i = j := by
  by_contra h
  let x := φ (G.vertex i)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show x+(1-x)=1 by rw [add_comm,sub_add_cancel]) with ha|hb
  · have hu := (ha.map φ.symm).map (G.epsilon j)
    rw [show φ.symm x = G.vertex i from φ.symm_apply_apply _,G.evaluate_vertex,
      if_neg (Ne.symm h)] at hu
    exact not_isUnit_zero hu
  · have hu := (hb.map φ.symm).map (G.epsilon i)
    rw [map_sub,map_one,show φ.symm x = G.vertex i from φ.symm_apply_apply _,
      map_sub,map_one,G.evaluate_vertex,if_pos rfl,sub_self] at hu
    exact not_isUnit_zero hu

include φ in
theorem one_vertex : ∃! _ : I, True := by
  obtain ⟨i⟩ := G.populated φ
  exact ⟨i,trivial,fun j _ => G.single φ j i⟩

#print axioms populated
#print axioms single
#print axioms one_vertex
end Gamma
end HigherReconstruction.PCDual.GZ
