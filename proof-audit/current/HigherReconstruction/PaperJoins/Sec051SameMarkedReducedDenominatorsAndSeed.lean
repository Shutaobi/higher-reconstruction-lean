import HigherReconstruction.JXCite

set_option autoImplicit false
noncomputable section

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing

universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D]
    [Algebra (O k) D] [IsScalarTower k (O k) D]
    {φ : Stable R M ≃ₐ[k] B} {Q : Parameter k B D}

namespace CechSupport.Lift
open CompletedLD
attribute [local instance] dualModule dualTower
variable (l m : Lift φ Q)

theorem sameMarkedScalarAction51 :
    letI := reducedScalars φ Q
    ∀ x : D, l.t • x = m.t • x := by
  letI := reducedScalars φ Q
  intro x
  exact (Algebra.smul_def l.t x).trans
    ((congrArg (fun a : D => a * x) (l.scalar.trans m.scalar.symm)).trans
      (Algebra.smul_def m.t x).symm)

variable (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (H : Matlis.Hull.Witness k R)

def sameMarkedSeedDual51 : l.Hom H ≃ₗ[R] m.Hom H :=
  (l.read res H).trans (m.read res H).symm

theorem sameMarkedSeedDual_layer51 (f : l.Hom H) :
    letI := reducedScalars φ Q
    ∀ (n : ℕ) (x : D), sameMarkedSeedDual51 l m res H f (Loc.layer m.t D n x) =
      f (Loc.layer l.t D n x) := by
  letI := reducedScalars φ Q
  intro n x
  have h := m.read_slot res H ((m.read res H).symm (l.read res H f)) n x
  calc
    _ = (m.read res H ((m.read res H).symm (l.read res H f)))
          (Parameter.slot (k:=k) n x) := h.symm
    _ = (l.read res H f) (Parameter.slot (k:=k) n x) := by
      rw [LinearEquiv.apply_symm_apply]
    _ = _ := l.read_slot res H f n x

theorem sameMarkedSeedDual_natural51 :
    letI := reducedScalars φ Q
    ∀ (g : Module.End R D) (f : l.Hom H),
      sameMarkedSeedDual51 l m res H (f.comp (Loc.onH l.t D g)) =
        (sameMarkedSeedDual51 l m res H f).comp (Loc.onH m.t D g) := by
  letI := reducedScalars φ Q
  intro g f
  apply LinearMap.ext
  intro z
  obtain ⟨n,x,rfl⟩ := Loc.rep m.t D z
  calc
    _ = (f.comp (Loc.onH l.t D g)) (Loc.layer l.t D n x) :=
      sameMarkedSeedDual_layer51 l m res H _ n x
    _ = f (Loc.layer l.t D n (g x)) := by rw [LinearMap.comp_apply, Loc.onH_layer]
    _ = _ := by
      rw [LinearMap.comp_apply, Loc.onH_layer, sameMarkedSeedDual_layer51]

/-- Transport the *whole*, End_R(D)-natural, completed local-duality witness
rather than requesting one more application of the external theorem. -/
def sameMarkedLocalDual51 (d : l.LocalDual H) : m.LocalDual H where
  duality := d.duality.trans (sameMarkedSeedDual51 l m res H)
  natural := by
    letI := reducedScalars φ Q
    intro g v
    calc
      _ = sameMarkedSeedDual51 l m res H ((d.duality v).comp (Loc.onH l.t D g)) :=
        congrArg (fun f : l.Hom H => sameMarkedSeedDual51 l m res H f) (d.natural g v)
      _ = _ := sameMarkedSeedDual_natural51 l m res H g (d.duality v)

theorem sameMarkedLocalDual_completed_read51 (d : l.LocalDual H) (v : Target φ Q) :
    ((sameMarkedLocalDual51 l m res H d).completed res).duality v =
      (d.completed res).duality v := by
  change m.read res H ((m.read res H).symm (l.read res H (d.duality v))) =
    l.read res H (d.duality v)
  exact (m.read res H).apply_symm_apply _

/-- The source's support and finiteness conditions are discharged by the actual
reduced module of the same Q.  No uniqueness of the lifts in R is asserted. -/
def sameMarkedStacks51 [IsNoetherianRing R] [Module.Finite R M]
    (s : l.Stacks H) : m.Stacks H := by
  letI := reducedScalars φ Q
  intro _ _
  exact sameMarkedLocalDual51 l m res H (l.applyCitation H s)

#print axioms sameMarkedLocalDual51
#print axioms sameMarkedLocalDual_completed_read51
#print axioms sameMarkedStacks51

#print axioms sameMarkedScalarAction51
#print axioms sameMarkedSeedDual_layer51
#print axioms sameMarkedSeedDual_natural51

end CechSupport.Lift
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end