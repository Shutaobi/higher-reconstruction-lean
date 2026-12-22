import HigherReconstruction.IIFree
import HigherReconstruction.FEResult

/-!
# Reflexivity from the actual two adjacent free slices of the hypersurface presentation
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing Module
open scoped Classical
universe u
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 45000
variable {S R M N : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {m n : ℕ} 


namespace Reduced
variable [Module S M] [IsScalarTower S R M] {h : Hyp S R}
  {e : Slice S (Fin m → S) (Fin n → S) M} {d : Pair h m n}

theorem reflexive (r : Reduced e d) : IsReflexive R M := by
  constructor
  constructor
  · intro x y q
    apply r.inj
    funext i
    exact LinearMap.congr_fun q ((LinearMap.proj i).comp r.j)
  · intro φ
    letI := Double.finite R m
    obtain ⟨x,hx⟩ := (bijective_dual_eval R (Fin m → R)).2 (r.j.dualMap.dualMap φ)
    have at_f (f : Dual R (Fin m → R)) : f x = φ (f.comp r.j) := LinearMap.congr_fun hx f
    have z : r.a x = 0 := by
      funext i
      have row : ((LinearMap.proj i).comp r.a).comp r.j = 0 := by
        apply LinearMap.ext
        intro y
        exact congrFun ((r.a_exact (r.j y)).mpr ⟨y,rfl⟩) i
      exact (at_f ((LinearMap.proj i).comp r.a)).trans
        (by rw [row,map_zero];rfl)
    obtain ⟨y,hy⟩ := (r.a_exact x).mp z
    refine ⟨y, LinearMap.ext fun f => ?_⟩
    obtain ⟨g,hg⟩ := r.dual_right f
    have eq : g.comp r.j = f := LinearMap.ext hg
    change f y = φ f
    exact (hg y).symm.trans ((congrArg g hy).trans ((at_f g).trans (congrArg φ eq)))

#print axioms reflexive
end Reduced

theorem mcm_reflexive [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [IsLocalRing R] [Module.Finite R M] {d : ℕ}
    (h : Hyp S R) (sys : Depth.Parameters S (d+1)) (depth : Depth.AtLeast R M d) :
    IsReflexive R M := by
  letI : Module S M := Module.compHom M (algebraMap S R)
  letI : IsScalarTower S R M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨_,_,⟨e⟩⟩ := mcm_presentation h sys depth
  obtain ⟨_,first⟩ := h.pair e
  obtain ⟨r⟩ := reduced_of first
  exact r.reflexive

#print axioms mcm_reflexive

end HigherReconstruction.FiniteQuotient.Recognition.Periodic

