import HigherReconstruction.GJFunctor
import HigherReconstruction.PeifferPresentation
import HigherReconstruction.HHCOSPathMap

/-!
# The ordinary graded dg algebra as a strict COS algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.Handoff
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.HHPrimitive
open HigherReconstruction.PeifferBar
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.HHBarMap.DGSide
open Ordinary GZ.Jacobi
open scoped Classical
universe u
variable {k : Type u} [Field k] {S T U : DG k}

def good (S : DG k) : GoodDGCut.Model k S.T where
  gr := S.gr
  one₀ := S.one_mem
  mulC := fun h g => S.weight h g
  leibniz := by
    intro i x hx y
    rcases le_or_gt i 0 with hi|hi
    · rw [S.deriv hx,Discrete.parity,show (-i).toNat = i.natAbs from by omega]
    · rw [S.negative hi hx,zero_mul,map_zero,zero_mul,zero_mul,smul_zero,add_zero]

def obj (S : DG k) : COS.AlgebraDG k := Windows.dg (good S) S.direct

def coho (S : DG k) (i : ℤ) : (whole S.gr).H i ≃ₗ[k] COS.H (obj S) i :=
  Windows.raw (good S) S.direct i

def strict (f : DG.Map S T) :
    StrictDG (obj S).W (obj S).d (obj T).W (obj T).d :=
  ⟨f.alg,fun h => f.degree h,f.comm⟩

theorem onH (f : DG.Map S T) (i : ℤ) (x : (whole S.gr).H i) :
    (strict f).onH i (coho S i x) =
    coho T i ((wholeMap f.chain).onH i x) := by
  obtain ⟨x,rfl⟩ := ((whole S.gr).Bd i).mkQ_surjective x
  rfl

theorem quasi (f : DG.Arrow S T) : (strict f.toMap).QuasiIso := by
  intro i
  constructor
  · intro a b e
    obtain ⟨a,rfl⟩ := (coho S i).surjective a
    obtain ⟨b,rfl⟩ := (coho S i).surjective b
    rw [onH,onH] at e
    exact congrArg (coho S i) ((f.quasi i).1 ((coho T i).injective e))
  · intro y
    obtain ⟨y,rfl⟩ := (coho T i).surjective y
    obtain ⟨x,rfl⟩ := (f.quasi i).2 y
    exact ⟨_,onH _ _ x⟩

def edge (f : DG.Arrow S T) : COS.Edge (obj S) (obj T) :=
  ⟨strict f.toMap,quasi f⟩

#print axioms obj
#print axioms edge
end HigherReconstruction.PCDual.Handoff
