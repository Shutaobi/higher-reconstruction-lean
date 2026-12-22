import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.FiniteType

/-! Definitions for the cited regularity input, not axioms proving
regularity.  A chain of length n has n+1 prime ideals. At a prime,
the maximal ideal is the image of that same prime in its localization.
Its finite minimal number of generators must equal the Krull dimension
of that local ring. This permits globally unbounded dimension. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalRegularitySemantics

universe u

def PrimeChainOfLength (R : Type u) [CommRing R] (n : ℕ) : Prop :=
  ∃ p : Fin (n + 1) → Ideal R, StrictMono p ∧ ∀ j, (p j).IsPrime

def KrullDimensionExactly (R : Type u) [CommRing R] (n : ℕ) : Prop :=
  PrimeChainOfLength R n ∧ ∀ m, PrimeChainOfLength R m → m ≤ n

def MinimalGeneratorCount {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) : Prop :=
  (∃ a : Fin n → R, Ideal.span (Set.range a) = I) ∧
    ∀ (m : ℕ) (a : Fin m → R), Ideal.span (Set.range a) = I → n ≤ m

abbrev PrimeLocalRing {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :=
  Localization p.primeCompl

def primeLocalMaximal {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    Ideal (PrimeLocalRing p) :=
  Ideal.map (algebraMap R (PrimeLocalRing p)) p

def RegularLocalAt {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] : Prop :=
  IsNoetherianRing (PrimeLocalRing p) ∧
    ∃ n : ℕ, KrullDimensionExactly (PrimeLocalRing p) n ∧ MinimalGeneratorCount (primeLocalMaximal p) n

def RegularRing (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (p : Ideal R) (hp : p.IsPrime), letI := hp; RegularLocalAt p

end HigherReconstruction.D5Contact.HROriginalRegularitySemantics
