import HigherReconstruction.HJList
import HigherReconstruction.FEResult

/-!
# Two finite free covers from the actual MCM hypothesis
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
variable {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
set_option maxHeartbeats 1400000



/-- Opposite exact slices of a finite period-two presentation. -/
structure Cycle (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] where
  B : Type u
  [badd : AddCommGroup B]
  [bmod : Module R B]
  [bf : Module.Finite R B]
  m : ℕ
  n : ℕ
  p : Slice R B (Fin n → R) M
  q : Slice R M (Fin m → R) B

attribute [instance] Cycle.badd Cycle.bmod Cycle.bf

theorem two {S : Type u} [CommRing S] [IsLocalRing S] [IsDomain S] [IsNoetherianRing S]
    [IsLocalRing R] [Algebra S R] [Module.Finite R M] {d : ℕ}
    (h : Hyp S R) (sys : Depth.Parameters S (d+1)) (cm : Depth.AtLeast R M d) :
    Nonempty (Cycle R M) := by
  letI : Module S M := Module.compHom M (algebraMap S R)
  letI : IsScalarTower S R M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨m,n,⟨e⟩⟩ := mcm_presentation h sys cm
  obtain ⟨b,first⟩ := h.pair e
  obtain ⟨r⟩ := reduced_of first
  exact ⟨{ B := LinearMap.range r.a
           bf := Module.Finite.of_surjective r.a.rangeRestrict r.range_onto
           m := m
           n := n
           p := r.left
           q := r.right }⟩

#print axioms Cycle
#print axioms two

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

