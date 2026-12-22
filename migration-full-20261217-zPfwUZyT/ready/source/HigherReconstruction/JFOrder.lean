import HigherReconstruction.JBDomain
import HigherReconstruction.JFBasic
import HigherReconstruction.HJFinite

/-!
# §7.4 the precise IW 2.23 input on the original noncommutative order
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



namespace OneCurve

/-- Ordinary finite right global dimension. A single bound applies to
all right modules, not just modules annihilated by the chosen corner.
The bound need not a priori be three. -/
def FiniteRight (L : Type u) [Ring L] : Prop :=
  ∃ n : ℕ, ∀ (Y : Type u) [AddCommGroup Y] [Module Lᵐᵒᵖ Y], Syzygy Lᵐᵒᵖ n Y

/-- The used direction of the external Iyama–Wemyss Lemma 2.23.
Its normal 3-sCY domain is specialized to a complete normal local
three-dimensional hypersurface. This is a universal external criterion,
not the assumption that the chosen summand already yields an NCCR.
The right-action convention is explicit at both ends. -/
def IW223.{v} : Prop :=
  ∀ (S R P : Type v) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
    [IsAdicComplete (maximalIdeal R) R] [AddCommGroup P] [Module R P]
    [Nontrivial P] [Module.Finite R P] [Module.IsReflexive R P],
    Depth.Parameters S 4 → Hyp S R → Height.Normal R → PrimeGrowth.Three R →
    Depth.AtLeast R (Module.End R P) 3 → FiniteRight (Module.End R P) →
    ThirdProjective (Module.End R P)ᵐᵒᵖ

/-- Algebraic outputs used from VdB A, B, 3.2.10 and 3.2.11,
for the *specific* chosen pushforward R ⊕ M. The depth of R ⊕ M
itself is not another premise. -/
structure Push (R M : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] :
    Prop where
  finite : Module.Finite R M
  indecomp : ResidueDual.Node.Indecomp R M
  nonfree : ¬ Module.Free R M
  mcmEnd : Depth.AtLeast R (Module.End R (R × M)) 3
  gldim : FiniteRight (Module.End R (R × M))

namespace Push
variable (p : Push R M)

include p in
omit [IsNoetherianRing R] [IsDomain R] in
theorem noFree : IsEmpty (Corner R M) := basic p.indecomp p.nonfree

include p in
omit [IsNoetherianRing R] [IsDomain R] in
theorem mcm : Depth.AtLeast R (R × M) 3 := by
  letI := p.finite
  letI : Module.Finite R (R × M) := Fibre.McKay.finite_pair
  exact Depth.generator p.mcmEnd

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
  [Algebra S R] (s : Depth.Parameters S 4) (h : Hyp S R) (n : Height.Normal R)

include p s h in
omit [IsNoetherianRing R] [IsDomain R] in
theorem reflexive : Module.IsReflexive R (R × M) := by
  letI := p.finite
  letI : Module.Finite R (R × M) := Fibre.McKay.finite_pair
  exact mcm_reflexive h s p.mcm

variable [IsAdicComplete (maximalIdeal R) R] (iw : IW223.{u})
include p s h n iw in
theorem third : ThirdProjective (Γ)ᵐᵒᵖ := by
  letI := p.finite
  letI : Module.Finite R (R × M) := Fibre.McKay.finite_pair
  letI := p.reflexive s h
  exact iw S R (R × M) s h n (LowPrime.dimension s h p.mcmEnd) p.mcmEnd p.gldim

variable (r : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (z : ¬ regularSystem (maximalIdeal R))

def order : Order k R M :=
  LowPrime.nccr s h n r z p.mcmEnd (p.third s h n iw)

theorem asOrder :
    (LowPrime.modifying s h n r z p.mcmEnd p.noFree).asOrder (p.third s h n iw) =
      p.order s h n iw r z := rfl

#print axioms noFree
#print axioms mcm
#print axioms reflexive
#print axioms third
#print axioms order
#print axioms asOrder
end Push
#print axioms FiniteRight
#print axioms IW223
end OneCurve
end HigherReconstruction.PeifferBar.Adjoined.Modifying

