import HigherReconstruction.DiagonalBRTVActualKoszulFoldHom31
import HigherReconstruction.DiagonalAcyclic
import Mathlib.Algebra.Module.Projective

/-! The native cycles and split surjections of a bounded acyclic complex
of projectives. Descend from the original upper cochain bound. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R] (X : BoundedCoh R)

abbrev boundedAcyclicCycles31 (n : ℤ) := LinearMap.ker (X.cochain.d n)

def boundedAcyclicIntoCycles31 (n : ℤ) :
    X.cochain.X n →ₗ[R] boundedAcyclicCycles31 X (n+1) :=
  (X.cochain.d n).codRestrict _ (fun x => X.cochain.dd n x)

theorem boundedAcyclicIntoCycles_surjective31 (h : Acyclic X.cochain) (n : ℤ) :
    Function.Surjective (boundedAcyclicIntoCycles31 X n) := by
  intro z
  obtain ⟨y,hy⟩ := h n z.val z.property
  exact ⟨y,Subtype.ext hy⟩

def boundedAcyclicCycleRetract31 (n : ℤ)
    (s : boundedAcyclicCycles31 X (n+1) →ₗ[R] X.cochain.X n)
    (hs : (boundedAcyclicIntoCycles31 X n).comp s = LinearMap.id) :
    X.cochain.X n →ₗ[R] boundedAcyclicCycles31 X n :=
  (LinearMap.id - s.comp (boundedAcyclicIntoCycles31 X n)).codRestrict _ (by
    intro x
    change X.cochain.d n (x-s (boundedAcyclicIntoCycles31 X n x)) = 0
    rw [map_sub]
    have e := congrArg Subtype.val (LinearMap.congr_fun hs (boundedAcyclicIntoCycles31 X n x))
    change X.cochain.d n (s (boundedAcyclicIntoCycles31 X n x)) = X.cochain.d n x at e
    rw [e,sub_self])

theorem boundedAcyclicCycleRetract_split31 (n : ℤ)
    (s : boundedAcyclicCycles31 X (n+1) →ₗ[R] X.cochain.X n)
    (hs : (boundedAcyclicIntoCycles31 X n).comp s = LinearMap.id) :
    (boundedAcyclicCycleRetract31 X n s hs).comp (boundedAcyclicCycles31 X n).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : boundedAcyclicIntoCycles31 X n x.val = 0 := Subtype.ext x.property
  change x.val - s (boundedAcyclicIntoCycles31 X n x.val) = x.val
  rw [hx,map_zero,sub_zero]

theorem boundedAcyclicCycles_projective_step31 (h : Acyclic X.cochain) (n : ℤ)
    (hn : Module.Projective R (X.cochain.X n))
    (hn' : Module.Projective R (boundedAcyclicCycles31 X (n+1))) :
    Module.Projective R (boundedAcyclicCycles31 X n) := by
  letI := hn
  letI := hn'
  obtain ⟨s,hs⟩ := (boundedAcyclicIntoCycles31 X n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundedAcyclicIntoCycles_surjective31 X h n))
  exact Module.Projective.of_split (boundedAcyclicCycles31 X n).subtype
    (boundedAcyclicCycleRetract31 X n s hs) (boundedAcyclicCycleRetract_split31 X n s hs)

theorem boundedAcyclicCycles_projective_top31 (n : ℤ) (hn : X.upper ≤ n)
    (hp : Module.Projective R (X.cochain.X n)) :
    Module.Projective R (boundedAcyclicCycles31 X n) := by
  letI := hp
  let r : X.cochain.X n →ₗ[R] boundedAcyclicCycles31 X n :=
    (LinearMap.id : X.cochain.X n →ₗ[R] X.cochain.X n).codRestrict _ (fun x =>
      X.outside_zero (n+1) (Or.inr (by omega)) (X.cochain.d n x))
  exact Module.Projective.of_split (boundedAcyclicCycles31 X n).subtype r
    (LinearMap.ext fun x => Subtype.ext rfl)

theorem boundedAcyclicCycles_projective31 (h : Acyclic X.cochain)
    (hp : ∀ n, Module.Projective R (X.cochain.X n)) (n : ℤ) :
    Module.Projective R (boundedAcyclicCycles31 X n) := by
  have step : ∀ m : ℕ, Module.Projective R (boundedAcyclicCycles31 X (X.upper-(m:ℤ))) := by
    intro m
    induction m with
    | zero =>
        exact boundedAcyclicCycles_projective_top31 X _ (by omega) (hp _)
    | succ m hm =>
        apply boundedAcyclicCycles_projective_step31 X h _ (hp _)
        rw [show X.upper-((m+1:ℕ):ℤ)+1=X.upper-(m:ℤ) by omega]
        exact hm
  by_cases hn : X.upper ≤ n
  · exact boundedAcyclicCycles_projective_top31 X n hn (hp n)
  · have e : X.upper-((X.upper-n).toNat:ℤ)=n := by omega
    exact e ▸ step (X.upper-n).toNat

#print axioms boundedAcyclicIntoCycles_surjective31
#print axioms boundedAcyclicCycleRetract_split31
#print axioms boundedAcyclicCycles_projective_step31
#print axioms boundedAcyclicCycles_projective_top31
#print axioms boundedAcyclicCycles_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
