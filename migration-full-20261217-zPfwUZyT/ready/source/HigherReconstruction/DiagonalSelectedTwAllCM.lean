import HigherReconstruction.NQTakahashi
import HigherReconstruction.KEBack
import HigherReconstruction.DiagonalSelectedTwCMProbes

/-!
# Stable CM support in arbitrary dimension; no domain assumption
Use an ordinary regular parameter system in the local ring at a
prime. Only the closed family and inverse-image parts of classification
and the inverse law on nonempty thick subcategories are needed.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
open Characteristic.K.HExt.Polar Periodic FiniteQuotient FiniteQuotient.Recognition.Periodic
open ResidueDual.Node.Chart OneCurve.Four
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
abbrev Objects (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ) :=
  {U : BRTV.Coh R // Models.AtDepth d U}

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ}

def parameters (P : Ideal R) [P.IsPrime] : Prop :=
  letI := Support.local_at P
  ∃ l : List (Localization P.primeCompl),
    Depth.ideal l = IsLocalRing.maximalIdeal (Localization P.primeCompl) ∧
      Depth.Weak (Localization P.primeCompl) l

def singular (R : Type) [CommRing R] : Set (Ideal R) :=
  {P | ∃ h : P.IsPrime, letI := h; ¬ parameters P}

def stable (U : Objects R d) : Set (Ideal R) :=
  {p | ∃ hp : p.IsPrime, (1 : Stable (Localization (@Ideal.primeCompl R _ p hp))
    (LocalizedModule (@Ideal.primeCompl R _ p hp) U.val.M)) ≠ 0}

theorem locus (U : Objects R d) : stable U = Support.nonfree R U.val.M := by
  ext p
  constructor
  · rintro ⟨hp,z⟩
    letI := hp
    letI := Support.local_at p
    letI := (Support.cover R U.val.M).loc_finite p.primeCompl
    exact ⟨hp,fun h => z ((Tak.zero_iff_free (Localization p.primeCompl)
      (LocalizedModule p.primeCompl U.val.M)).mpr h)⟩
  · rintro ⟨hp,z⟩
    letI := hp
    letI := Support.local_at p
    letI := (Support.cover R U.val.M).loc_finite p.primeCompl
    exact ⟨hp,fun h => z ((Tak.zero_iff_free (Localization p.primeCompl)
      (LocalizedModule p.primeCompl U.val.M)).mp h)⟩

def supp (P : Objects R d → Prop) : Set (Ideal R) :=
  {q | ∃ U : Objects R d, P U ∧ q ∈ stable U}

def inverse (Z : Set (Ideal R)) (U : Objects R d) : Prop := stable U ⊆ Z

theorem upwards [IsNoetherianRing R] (U : Objects R d) : Tak.ClosedUnder (stable U) := by
  rw [locus,← Support.stable_locus (Support.cover R U.val.M)]
  intro p hp q hq h
  exact ⟨hq,hp.2.trans h⟩

structure Classification (C : Cat.{0} (Objects R d)) : Prop where
  inside : ∀ P, C.Thick P → (∃ X, P X) → supp P ⊆ singular R
  thick : ∀ Z, Tak.ClosedUnder Z → Z ⊆ singular R → C.Thick (inverse Z)
  recover : ∀ P, C.Thick P → (∃ X, P X) → inverse (supp P) = P

theorem two [IsNoetherianRing R] {C : Cat.{0} (Objects R d)} (t : Classification C)
    (U V : Objects R d) : C.thickOf U V ↔
    Support.nonfree R V.val.M ⊆ Support.nonfree R U.val.M := by
  rw [← locus V,← locus U]
  have top : C.Thick (fun _ => True) := by
    constructor <;> intros <;> trivial
  have within : stable U ⊆ singular R :=
    fun _ h => t.inside _ top ⟨U,trivial⟩ ⟨U,trivial,h⟩
  constructor
  · intro h
    exact h _ (t.thick (stable U) (upwards U) within) (fun _ z => z)
  · intro sub P closed hu
    rw [← t.recover P closed ⟨U,hu⟩]
    exact fun q h => ⟨U,hu,sub h⟩

#print axioms locus
#print axioms upwards
#print axioms two

variable {k : Type} [Field k] [Algebra k R]

structure Buchweitz (Y : Cat.World.{0,1} k)
    (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)
    (d : ℕ) where
  C : Cat.{0} (Objects R d)
  cones : C.Cones
  map : Cat.Functor C Y.G (fun W => Γ W.val.M)
  full : map.FullyFaithful

namespace Buchweitz
variable {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (b : Buchweitz Y Γ d) {I : Type} [Fintype I] [DecidableEq I]
  {E : Equation k I R} (p : Models E Y Γ) (base : Depth.AtLeast R R d)

include p base in
theorem onto : b.map.Equivalence := by
  refine ⟨b.full,fun y => ?_⟩
  obtain ⟨V,⟨a⟩⟩ := p.actual_cover y
  let W : Objects R d := ⟨(BRTV.Fibre.ofEquiv E.coords).cokernel V,Models.cm_at E base V⟩
  exact ⟨W,⟨a.back0⟩⟩

include p base in
theorem reflects (fill : Y.G.Fill) (U V : Objects R d) :
    Y.G.thickOf (Γ U.val.M) (Γ V.val.M) ↔ b.C.thickOf U V := by
  constructor
  · intro h P closed hu
    have e := b.onto p base
    obtain ⟨A,ha,⟨a⟩⟩ := h _ (e.transport_thick b.cones fill closed)
      ⟨U,hu,⟨Cat.Iso.refl Y.G _⟩⟩
    exact b.full.split closed ha a.back0.grade a.back0.cog a.back0.left
  · intro g P closed hu
    exact g _ (b.map.preimage closed) hu

include p base in
theorem classified [IsNoetherianRing R] (fill : Y.G.Fill) (t : Classification b.C) :
    Models.OnCM Y Γ d :=
  fun U V hu hv => (b.reflects p base fill ⟨U,hu⟩ ⟨V,hv⟩).trans (two t _ _)

#print axioms onto
#print axioms reflects
#print axioms classified
end Buchweitz
end HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
end
