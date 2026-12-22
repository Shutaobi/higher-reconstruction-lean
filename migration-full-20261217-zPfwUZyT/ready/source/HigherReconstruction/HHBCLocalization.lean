import HigherReconstruction.HHBCAdjoin

/-!
## Applicability of the named BCL theorem

The left-properness condition in BCL Prop. 9.6 is secured over a field
(Theorem 2.14, Remark 2.15).  The discrete coefficient ring, strict
idempotent, supported generator and *free* algebra universal property
are all checked below.  Prop. 9.2, Theorem 4.26 and Corollary 4.29,
in their right-module formulation, supply the only localization input.

We use cohomological indexing: h has degree -1 and d(h)=e.
The opposite-ring convention for right modules is reflected by
μ_{ab}(x)=μ_b(μ_a(x)), with no sign on graded maps between right
modules; the Hom differential has the usual graded sign.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ A Q R B I S T X Y Z : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup S] [Module k S]
  [AddCommGroup T] [Module k T]

open Adjoined

structure FreelyKills (j : Arrow D P) (e : Λ) (t : Q) : Prop where
  discrete : ∀ n, D.weight n = if n = 0 then ⊤ else ⊥
  zero : D.dQ = 0
  idempotent : e * e = e
  left : j.alg e * t = t
  right : t * j.alg e = t
  grade : t ∈ P.weight (-1)
  contracts : P.dQ t = j.alg e
  universal : ∀ (C : Type u) [Ring C] [Algebra k C] (f : Λ →ₐ[k] C) (z : C),
    f e * z = z → z * f e = z →
    ∃! g : Q →ₐ[k] C, (∀ x, g (j.alg x) = f x) ∧ g t = z

/-- Named external theorem in coordinates on arbitrary right dg modules.
No NCCR, Ext, simple modules, choices of resolutions or bar conditions. -/
def BraunChuangLazarev (k : Type u) [Field k] : Prop :=
  ∀ {Λ R A Q B I : Type u} [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring Q] [Algebra k Q]
    {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
    (j : Arrow D P) (e : Λ) (t : Q), FreelyKills j e t → FullyFaithful j

variable [Nontrivial Λ] (X : HAdjoin.Data k Λ) [Nontrivial X.words.fragment.H0]

theorem actual_model : FreelyKills (adjoin X) X.e X.hc := by
  obtain ⟨ie,l,r,grade,d,_,_⟩ := presentation_checks X
  refine ⟨?_,?_,ie,l,r,grade,d,?_⟩
  · intro n
    exact (NCCR.basis k Λ).weight_eq (NCCR.augmentation k Λ) n
  · exact (NCCR.basis k Λ).dQ_eq (NCCR.augmentation k Λ)
  · intro C _ _ f z hl hr
    exact X.universal f z hl hr

theorem full_on_right (bcl : BraunChuangLazarev k) : FullyFaithful (adjoin X) :=
  bcl (adjoin X) X.e X.hc (actual_model X)

/-- TeX §5.3, the restriction used by the independent global-dimension
and CY arguments. In particular this does not assume either of them. -/
theorem restriction (bcl : BraunChuangLazarev k) :
    Restriction (presentation X) X.words.fragment.q :=
  actual_restriction X (full_on_right X bcl)

#print axioms actual_model
#print axioms full_on_right
#print axioms restriction
end HigherReconstruction.PeifferBar.NCCR.BCL
end
