import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # The dimension slot of the actual prime-local End in §§6–7

Write P = R × M and G = End_R(P) for the original pre-deletion algebra.
The scalar ring at a prime p is exactly `Localization p.primeCompl` (the
`FAResidue.loc` carrier), not a completed or reduced prime slice. The
lemma identifies its dimension with the height of that same prime.

**Applicability ledger.** In Iyama–Wemyss, arXiv:1007.1296, Defs. 1.6–1.7
and Lemma 2.23, the non-singular-order assertion is an all-prime assertion
on the central localizations of G. For the normal 3-sCY input use the
actual R and Prop. 2.20 (Gorenstein, equi-codimensional, dimension three).
The original Gorenstein named witness is Stacks 032C, 0AWX, 0BJJ on the
actual four-variable equation; normality remains X.normal. The previously
queued whole-base dimension conversion is separate from this lemma.

* **Finite and reflexive:** JHInput/JFSource obtain the original Push
  from the same cover, Murayama and VdB inputs. HJFinite gives finite P;
  finite G follows by the pinned Noetherian linear-Hom instance. JFOrder
  proves reflexivity of this P, not of a substitute P. Its free R summand
  makes it nonzero. Scalars on G are faithful by evaluation at (1,0).
* **CM:** Push.mcmEnd is the true length-three regular-sequence witness on
  G. FEMove/FCDrop include elements in the maximal ideal and a nonzero
  final quotient, not just weak regularity. With dim R = 3, the depth
  upper bound (Stacks 00LK) makes G maximal CM (00NF). For VdB's second
  homological homogeneity condition localize this same finite CM module
  (Stacks 0AAG); its central scalar copy of R gives full support.
* **Global dimension:** Push.gldim is a *field of that same conditional
  geometric Push*. FiniteRight quantifies a single ordinary projective
  dimension bound over right G-modules. IW §1.6 composes from left to
  right and uses left modules, so this matches the printed End convention
  on P. The archived IW223 consumer only returns ThirdProjective on
  G opposite; it does not export the full all-prime conclusion of 2.23.
* **Actual stalk:** G_p is the central localization at this very prime.
  The staged HR67OriginalHKEndPrimeCentralRingEquiv compares it with
  End_{R_p}(P_p), with the same numerator and free projector, but is
  still gated. Its role is transport of the conditional conclusion, not
  proving a global bound or serving as a premise of the paper's 2.23.
  CM may be applied directly to the localized R-module of G; the ring
  equivalence is not needed to derive its CM property.

The named implication is IW 2.22(2), 2.21, 2.17(4→1), as used in 2.23:
given the genuine global finite bound and CM, the exact conclusion is
gl.dim(G_p) = dim(R_p) for every p, not three at each prime. Van den Bergh,
arXiv:math/0211064v2, §3 (H1)–(H2) and §4 Lemma 4.2 give the matching
right-module formulation. This file checks the commutative dimension
label only; it encodes neither homological homogeneity nor the quoted
theorems as axioms.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

theorem originalBasePrimeKrullDim_eq_height {R : Type*} [CommRing R]
    (p : Ideal R) [hp : p.IsPrime] :
    ringKrullDim (Localization p.primeCompl) =
      (↑(Order.height (⟨p, hp⟩ : PrimeSpectrum R)) : WithBot ENat) := by
  calc
    _ = Order.krullDim (Set.Iic (⟨p, hp⟩ : PrimeSpectrum R)) :=
      Order.krullDim_eq_of_orderIso
        (IsLocalization.AtPrime.primeSpectrumOrderIso (Localization p.primeCompl) p)
    _ = _ := (Order.height_eq_krullDim_Iic (⟨p, hp⟩ : PrimeSpectrum R)).symm

#print axioms originalBasePrimeKrullDim_eq_height

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
