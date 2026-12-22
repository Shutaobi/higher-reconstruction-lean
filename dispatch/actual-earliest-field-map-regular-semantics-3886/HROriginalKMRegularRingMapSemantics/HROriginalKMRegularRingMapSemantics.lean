import HROriginalKMRegularRingSemantics
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Geometrically regular fibers and G-rings for the named external
regularity theorem statements. At p the residue is Frac(A/p) with its
canonical map from A. Every finite field extension tests the same
fiber, namely E tensor_A B with this scalar map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalRegularitySemantics
open scoped TensorProduct

universe u
variable {A B : Type u} [CommRing A] [CommRing B]

abbrev PrimeResidueFraction (p : Ideal A) := FractionRing (A ⧸ p)

def primeResidueRead (p : Ideal A) : A →+* PrimeResidueFraction p :=
  (algebraMap (A ⧸ p) (PrimeResidueFraction p)).comp (Ideal.Quotient.mk p)

def GeometricallyRegularFiber (f : A →+* B) (p : Ideal A) : Prop :=
  ∀ (E : Type u) [Field E] (e : PrimeResidueFraction p →+* E),
    letI : Algebra (PrimeResidueFraction p) E := e.toAlgebra
    letI : Algebra A E := (e.comp (primeResidueRead p)).toAlgebra
    letI : Algebra A B := f.toAlgebra
    Module.Finite (PrimeResidueFraction p) E → RegularRing (E ⊗[A] B)

def RegularRingMap (f : A →+* B) : Prop :=
  letI : Algebra A B := f.toAlgebra
  Module.Flat A B ∧ ∀ p : Ideal A, p.IsPrime → GeometricallyRegularFiber f p

def G_Ring (A : Type u) [CommRing A] : Prop :=
  IsNoetherianRing A ∧ ∀ (p : Ideal A) (hp : p.IsPrime),
    letI := hp
    RegularRingMap (algebraMap (PrimeLocalRing p)
      (AdicCompletion (primeLocalMaximal p) (PrimeLocalRing p)))

end HigherReconstruction.D5Contact.HROriginalRegularitySemantics
