import HigherReconstruction.PeifferExactImage
import HigherReconstruction.PeifferRightResolution

/-! # Right global dimension gives generation by the full module G
The induction follows the given finite projective resolution after applying
(−)e. It uses no input about thick closure of a chosen module.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
open Periodic
universe u v
variable {T : Type u} [CommRing T] {O : Type v} {D : Cat.{u} O}
  {Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O}

namespace ExactImage
open Corner
variable {G : Type u} [AddCommGroup G] [Module T G] [Module.Finite T G]
  [IsNoetherianRing T]
  (F : ExactImage T D Γ) (C : Corner T G)
  {P : O → Prop} (th : D.Thick P) (sh : D.Shifts) (co : D.Cones)
  (hg : P (Γ G))


include F th sh co hg in
theorem projective (X : Type u) [AddCommGroup X] [Module T X]
    [Module (Module.End T G)ᵐᵒᵖ X] [IsScalarTower T (Module.End T G)ᵐᵒᵖ X]
    [Module.Finite T X] [Module.Projective (Module.End T G)ᵐᵒᵖ X] :
    P (Γ (C.cutE X)) := by
  obtain ⟨n,i,p,e⟩ := C.proj_retract (X:=X)
  exact F.retract th i p e (F.powers th sh co hg n)

include F th sh co hg in
theorem resolved {X : Type u} [AddCommGroup X] [Module T X]
    [Module (Module.End T G)ᵐᵒᵖ X] [IsScalarTower T (Module.End T G)ᵐᵒᵖ X]
    [Module.Finite T X] {n : ℕ} (r : Resolution T (Module.End T G)ᵐᵒᵖ X n) :
    P (Γ (C.cutE X)) := by
  induction r with
  | base X => exact F.projective C th sh co hg X
  | step i p inj onto exactness rest ih =>
    obtain ⟨c,t⟩ := F.seq (C.cutMap i) (C.cutMap p) (C.cut_inj inj) (C.cut_onto onto)
      (C.cut_exact exactness)
    exact th.cone t ih (F.projective C th sh co hg _)

attribute [local instance] Corner.homRight Corner.homTower

variable (gd : ThreeBound T (Module.End T G)ᵐᵒᵖ)

include F C th sh co hg gd in
theorem at_module (N : Type u) [AddCommGroup N] [Module T N] [Module.Finite T N] :
    P (Γ N) := by
  obtain ⟨n,_,r⟩ := gd (G →ₗ[T] N)
  let e := C.evalHom N
  exact F.retract th e.symm.toLinearMap e.toLinearMap
    (LinearMap.ext (fun n => e.apply_symm_apply n)) (F.resolved C th sh co hg r)

/-- Meets every object up to shift and iso; an MCM representative is sufficient. -/
def Covers (T : Type u) [CommRing T] (D : Cat.{u} O)
    (Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O) : Prop :=
  ∀ y : O, ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module T N) (_ : Module.Finite T N)
    (s : ℤ), Nonempty (D.Iso y (Γ N) s)

include F C sh co gd in
theorem generates (cover : Covers T D Γ) : D.Generator (Γ G) := by
  intro P th hg y
  obtain ⟨N,_,_,_,_,⟨s⟩⟩ := cover y
  exact th.split s.grade s.cog s.left (F.at_module C th sh co hg gd N)

#print axioms resolved
#print axioms at_module
#print axioms generates
end ExactImage
end HigherReconstruction.FiniteQuotient

