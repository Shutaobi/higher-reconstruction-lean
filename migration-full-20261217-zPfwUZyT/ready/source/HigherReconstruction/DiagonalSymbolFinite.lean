import HigherReconstruction.DiagonalSymbolKernel
import HigherReconstruction.CorrectedCycleLifts
import HigherReconstruction.CompletedReductionBase

/-!
# The semilinear projection with any number of corrected axes
-/
namespace HigherReconstruction.DiagonalSymbolProjection
noncomputable section
open CompletedDiagonalOperators KoszulExteriorCone ExteriorSplit ExteriorCoordinates
open KoszulFiniteExtension PairedFiniteReduction
variable {R T V W : Type*} [CommRing R] [CommRing T]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]
  {f : R →+* T} {g : V →ₛₗ[f] W} {a : Module.Dual R V}

def base (f : R →+* T) (V : Type*) [AddCommGroup V] [Module R V] :
    V →ₛₗ[f] (Fin 0 → T) := 0

theorem base_apply (f : R →+* T) (x : Ext R V) :
    SemilinearExterior.map f (base f V) x =
      algebraMap T (Ext T (Fin 0 → T)) (f (aug x)) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes,SemilinearExterior.map_coefficient]; rfl
  | add x y hx hy => simp only [map_add,hx,hy]
  | ι_mul x v hx =>
    change SemilinearExterior.map f (base f V) (ExteriorAlgebra.ι R v * x) =
      algebraMap T (Ext T (Fin 0 → T)) (f (aug (ExteriorAlgebra.ι R v * x)))
    rw [map_mul,SemilinearExterior.map_ι,map_mul,aug_ι,zero_mul,map_zero,map_zero,base,
      LinearMap.zero_apply,map_zero,zero_mul]

def keep (f : R →+* T) (V : Type*) [AddCommGroup V] [Module R V] (n : ℕ) :
    (V × (Fin n → R)) →ₛₗ[f] (Fin n → T) :=
  (CorrectedCycleLifts.coeffVector f).comp (LinearMap.snd _ _ _)

theorem keep_split (f : R →+* T) (n : ℕ) (z : V × (Fin (n+1) → R)) :
    append (keep f V n) (baseSplit R V n z) =
    finSplitLast T n (keep f V (n+1) z) := rfl

theorem Exact.finite (ha : Exact a (base f V)) (n : ℕ) (w : Fin n → R) :
    Exact (sideWeight a w) (keep f V n) := by
  induction n with
  | zero =>
    have h := Exact.transport (emptyProd R V) (LinearEquiv.refl T (Fin 0 → T))
      (keep f V 0) (g := base f V) (fun _ => Subsingleton.elim _ _) ha
    have hr : a.comp (emptyProd R V).symm.toLinearMap = sideWeight a w := by
      rw [sideWeight,empty_dot,LinearMap.zero_comp,add_zero]
      rfl
    rwa [hr] at h
  | succ n ih =>
    have ht : ∀ z, keep f V (n+1) ((baseSplit R V n).symm z) =
        (finSplitLast T n).symm (append (keep f V n) z) := by
      intro z
      apply (finSplitLast T n).injective
      rw [LinearEquiv.apply_symm_apply,← keep_split,LinearEquiv.apply_symm_apply]
    have h := Exact.transport (baseSplit R V n).symm (finSplitLast T n).symm (keep f V (n+1))
      ht (Exact.step (w (Fin.last n)) (ih fun i => w i.castSucc))
    change Exact ((splitWeight (sideWeight a (fun i : Fin n => w i.castSucc))
      (w (Fin.last n))).comp (baseSplit R V n).toLinearMap) _ at h
    rwa [side_unsplit] at h

#print axioms base_apply
#print axioms keep_split
#print axioms Exact.finite
end
end HigherReconstruction.DiagonalSymbolProjection
