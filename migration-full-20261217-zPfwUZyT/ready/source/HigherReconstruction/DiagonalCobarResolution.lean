import HigherReconstruction.DiagonalCobarMaps
import HigherReconstruction.DiagonalCobarRecursion
import HigherReconstruction.DiagonalCobarContraction

/-! # The product cobar totalization is a genuine unbounded K-injective resolution -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}
namespace Cobar
variable (S : Cobar Q)

theorem orthogonal : RightOrthogonal S.total := by
  intro P hp n z hz
  have h₀ := S.view_d_zero P z
  rw [hz,map_zero] at h₀
  have hs (i : ℕ) := S.view_d_succ P i z
  simp only [hz,map_zero] at hs
  obtain ⟨y,hy,ht⟩ := S.solve P hp (fun i => S.view P i (n+1) z)
    h₀.symm (fun i => (hs i).symm)
  refine ⟨S.pack P y,S.view_ext P ?_⟩
  intro i
  cases i with
  | zero => rw [view_d_zero,view_pack,hy]
  | succ i => rw [view_d_succ,view_pack,view_pack,ht]

def resolve : Resolution (S.base 0) where
  J := S.total
  unit := S.unit
  iso := S.quasi
  localizes := S.orthogonal.injective

def fromSupply (s : Supply Q) (M : ModuleR Q) : Resolution M :=
  (build s M).resolve

#print axioms orthogonal
#print axioms resolve
#print axioms fromSupply
end Cobar
end
end HigherReconstruction.DiagonalEnriched
