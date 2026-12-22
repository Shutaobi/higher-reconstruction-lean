import HigherReconstruction.PeifferCorner
import HigherReconstruction.PeifferGeneralLinear

/-! # From a singular-locus bound to the geometric parameter

The geometric input is exactly local freeness of the modifying generator
off a locus of dimension ≤1. This may be taken to be the singular locus,
using localization of MCM modules and Auslander–Buchsbaum over the regular
local ring. These geometric facts are not proved here.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
open IsLocalRing ResidueDual.Series
universe u
variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]

def DimensionAtMostOne (L : Set (Ideal T)) : Prop :=
  ∀ P Q N : Ideal T, P.IsPrime → Q.IsPrime → N.IsPrime →
    P ∈ L → Q ∈ L → N ∈ L → P < Q → Q < N → False

def FreeOff (G : Type u) [AddCommGroup G] [Module T G] (L : Set (Ideal T)) : Prop :=
  ∀ (P : Ideal T) [P.IsPrime], P ∉ L →
    Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl G)

structure Locus (T G : Type u) [CommRing T] [AddCommGroup G] [Module T G] where
  singular : Set (Ideal T)
  dim : DimensionAtMostOne singular
  regular : FreeOff G singular

namespace Corner
variable (C : Corner T G)
  (k : Type u) [Field k] [Algebra k T] [Module k G] [IsScalarTower k T G]
  [IsDomain T] [Module.Finite T G]
  (B : Locus T G)

include B in
theorem support (P : Ideal T) [P.IsPrime] (h : supportIdeal T (C.A k) ≤ P) :
    P ∈ B.singular := by
  by_contra n
  haveI := B.regular P n
  exact C.avoided k P h

variable [IsLocalRing T]
include B in
theorem dim : DimOne (supportIdeal T (C.A k)) := by
  intro P Q hp hq h lt
  by_contra n
  have hQ := h.trans lt.le
  have m := lt_of_le_of_ne (le_maximalIdeal_of_isPrime Q) n
  exact B.dim P Q _ hp hq (inferInstance : (maximalIdeal T).IsPrime)
    (C.support k B P h) (C.support k B Q hQ)
    (C.support k B _ (hQ.trans m.le)) lt m

variable [IsNoetherianRing T]
include B in
theorem linear [Infinite k] (s : Set T) (hs : Ideal.span s = maximalIdeal T)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    ∃ t ∈ Submodule.span k s, t ∈ maximalIdeal T ∧
      Module.Finite k (C.A k ⧸ fibre k (C.A k) t) := by
  haveI := C.finite k
  exact linear_fibre s hs res (C.dim k B)

#print axioms support
#print axioms dim
#print axioms linear
end Corner
end HigherReconstruction.FiniteQuotient

