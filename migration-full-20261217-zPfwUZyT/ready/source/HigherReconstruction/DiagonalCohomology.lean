import HigherReconstruction.DiagonalEnrichedBoundaries

/-!
# Actual degreewise cohomology quotients and induced equivalences

The quotient is taken inside the kernel of the outgoing differential.
The incoming image uses all integer degrees, with no periodic collapse.
-/
namespace HigherReconstruction.DiagonalClasses
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v
variable {Λ : Type u} [CommRing Λ] {D E : Cochain.{u,v} Λ}
    {Q : Source.{u,v,0} Λ} {M N P : ModuleR Q} {n m t : ℤ}

abbrev cycles (D : Cochain.{u,v} Λ) (n : ℤ) := LinearMap.ker (D.d n)
def exacts (D : Cochain.{u,v} Λ) (n : ℤ) : Submodule Λ (cycles D n) :=
  (boundaries D n).comap (cycles D n).subtype
abbrev H (D : Cochain.{u,v} Λ) (n : ℤ) := (cycles D n) ⧸ exacts D n
abbrev cls (D : Cochain.{u,v} Λ) (n : ℤ) := (exacts D n).mkQ

theorem cls_eq (x y : cycles D n) :
    cls D n x = cls D n y ↔ x.val-y.val ∈ boundaries D n :=
  Submodule.Quotient.eq _

def onCycles (f : Chain D E) (n : ℤ) : cycles D n →ₗ[Λ] cycles E n :=
  (((f.app n).comp (cycles D n).subtype)).codRestrict (cycles E n) (by
    intro x
    change E.d n (f.app n x.val) = 0
    rw [f.comm,show D.d n x.val = 0 from x.property,map_zero])

def onH (f : Chain D E) (n : ℤ) : H D n →ₗ[Λ] H E n :=
  (exacts D n).mapQ (exacts E n) (onCycles f n) (fun x hx => boundary_map f x.val hx)

theorem onH_cls (f : Chain D E) (x : cycles D n) :
    onH f n (cls D n x) = cls E n (onCycles f n x) := rfl

theorem onH_bij (f : Chain D E) (h : Quasi f) (n : ℤ) : Function.Bijective (onH f n) := by
  constructor
  · intro x y he
    obtain ⟨x,rfl⟩ := (exacts D n).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (exacts D n).mkQ_surjective y
    have hb : f.app n x.val - f.app n y.val ∈ boundaries E n :=
      (cls_eq (onCycles f n x) (onCycles f n y)).mp he
    rw [← map_sub] at hb
    exact (cls_eq x y).mpr (boundary_detect f h _ (x-y).property hb)
  · intro z
    obtain ⟨z,rfl⟩ := (exacts E n).mkQ_surjective z
    obtain ⟨x,hx,hb⟩ := boundary_lift f h z.val z.property
    exact ⟨cls D n ⟨x,hx⟩,((cls_eq z (onCycles f n ⟨x,hx⟩)).mpr hb).symm⟩

def iso (f : Chain D E) (h : Quasi f) (n : ℤ) : H D n ≃ₗ[Λ] H E n :=
  LinearEquiv.ofBijective (onH f n) (onH_bij f h n)

theorem iso_cls (f : Chain D E) (h : Quasi f) (x : cycles D n) :
    iso f h n (cls D n x) = cls E n (onCycles f n x) := rfl

#print axioms onH_bij
#print axioms iso_cls
end
end HigherReconstruction.DiagonalClasses
