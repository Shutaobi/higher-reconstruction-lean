import HigherReconstruction.HHCOSTauCohomology

/-!
# §4.2: the comparison factors through the actual good truncation

The only Booth comparison input here (Setup 6.1.5, Definition 6.4.1,
Theorem 6.4.6) is a chosen unital dg arrow and bijections on its
cohomology in degrees ≤ 0. Identification of the endpoint dg algebras
with the geometric models is separate. We construct its factorization
and prove that the factor is a quasi-isomorphism. Unlike an arrow of the
zigzag groupoid, the original comparison need not be an equivalence.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide

variable {k : Type u} [Field k] {A L : AlgebraDG k}

structure Booth (A L : AlgebraDG k) where
  xi : StrictDG A.W A.d L.W L.d
  comparison : ∀ i : ℤ, i ≤ 0 → Function.Bijective (xi.onH i)

namespace Booth
variable (b : Booth A L) (h : A.Nonpositive)
include h

theorem piece {i : ℤ} {x : A.T} (hx : x ∈ A.W i) : b.xi.alg x ∈ L.piece i := by
  apply L.piece_mem.mpr
  refine ⟨b.xi.grade hx,?_,?_⟩
  · intro hi
    have p := A.valid.shift hx
    rw [h (i+1) (by omega),Submodule.mem_bot] at p
    rw [← b.xi.chain,p,map_zero]
  · intro hi
    rw [h _ hi,Submodule.mem_bot] at hx
    rw [hx,map_zero]

theorem space (x : A.T) : b.xi.alg x ∈ L.sub := by
  have t : (⨆ i, A.W i) ≤ L.space.comap b.xi.alg.toLinearMap := by
    apply iSup_le
    intro i a ha
    exact L.piece_le i (b.piece h ha)
  rw [A.valid.grading.submodule_iSup_eq_top] at t
  exact t (Submodule.mem_top : x ∈ (⊤ : Submodule k A.T))

def factor : StrictDG A.W A.d L.tau.W L.tau.d where
  alg := b.xi.alg.codRestrict L.sub (b.space h)
  grade := fun hx => b.piece h hx
  chain := fun x => Subtype.ext (b.xi.chain x)

theorem square : (b.factor h).thenMap L.incl = b.xi := by
  apply StrictDG.ext
  intro x
  rfl

theorem unique {p : StrictDG A.W A.d L.tau.W L.tau.d} (e : p.thenMap L.incl = b.xi) :
    p = b.factor h := by
  apply StrictDG.ext
  intro x
  exact Subtype.ext (congrArg (fun t => t.alg x) e)

theorem quasi : (b.factor h).QuasiIso := by
  intro i
  rcases le_or_gt i 0 with hi|hi
  · have e : ⇑(L.incl.onH i) ∘ ⇑((b.factor h).onH i) = ⇑(b.xi.onH i) := by
      funext x
      exact (StrictDG.thenMap_H _ _ i x).symm.trans
        (congrArg (fun t => t.onH i x) (b.square h))
    apply (Function.Bijective.of_comp_iff' (L.incl_bijective i hi) _).mp
    rw [e]
    exact b.comparison i hi
  · exact bijective_subsingleton _ (A.connective_of_nonpositive h i hi)
      (L.tau.connective_of_nonpositive L.tau_nonpositive i hi)

def edge : Edge A L.tau := ⟨b.factor h,b.quasi h⟩

end Booth

end HigherReconstruction.Periodic
