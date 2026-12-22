import HigherReconstruction.PeifferBarKernel
import HigherReconstruction.PeifferGoodCutAdjoin

/-!
# The ordinary h-adjoined dg quotient: literal comparison with its good cut

The map from the balanced word ring to the good-cut ring is multiplicative
on the full ambient algebra, commutes with the differentials, and preserves
the indicated even/odd coordinates individually. The source minimal model
and its strictly unital quasi-isomorphism are constructed without choosing
a linear section, a coefficient isomorphism or even a homogeneous basis
as external input.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

open TwoTerm
section Strict
variable {B Γ V : Type u} [Ring B] [Ring Γ] [Algebra k B] [Algebra k Γ]
  [AddCommGroup V] [Module k V]
  {X : Extension k A Λ D} {Y : Extension k B Γ V} (f : StrictMap X Y)

def onTotal : Total X →ₐ[k] Total Y where
  toFun x := (unwrap Y).symm (f.mapPair (unwrap X x))
  map_zero' := map_zero f.mapPair
  map_add' x y := map_add f.mapPair (unwrap X x) (unwrap X y)
  map_one' := f.map_unit
  map_mul' x y := f.map_μ (unwrap X x) (unwrap X y)
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change f.mapPair (r • TwoTerm.unit) = r • TwoTerm.unit
    rw [map_smul,f.map_unit]

theorem onTotal_d (P : Chart k Λ D) (Q : Chart k Γ V) (z : Total X) :
    onTotal f ((side X P).dQ z) = (side Y Q).dQ (onTotal f z) := by
  apply (unwrap Y).injective
  change f.mapPair (unwrap X ((side X P).dQ z)) = _
  rw [side_d,side_d]
  exact f.map_d (unwrap X z)
end Strict

private theorem intrinsic_computation {X : Extension k A Λ D} (u v : X.Choice) :
    let a := Kernel.actions u
    let p := Kernel.coefficients u
    a.kappa (minimal p u) = -a.kappa (p.cycle v) ∧
      (a.kappa (minimal p u) = 0 ↔ X.cls u v = 0) := by
  intro a p
  have h := signed_kappa p u v
  exact ⟨h,by rw [h,neg_eq_zero,p.kappa_zero_iff]⟩

namespace Adjoined
variable (W : HAdjoin.Data k Λ)

abbrev balanced := W.words.fragment.extension
abbrev cut := W.cutModel.fragment.extension

def algebraEquiv : Total (balanced W) ≃ₐ[k] Total (cut W) :=
  AlgEquiv.ofAlgHom (onTotal W.fromWords.strict) (onTotal W.toWords.strict)
    (by
      apply AlgHom.ext
      intro x
      apply (unwrap (cut W)).injective
      exact Prod.ext (W.fromTo_even (unwrap (cut W) x).1)
        (W.cutBalanced.apply_symm_apply (unwrap (cut W) x).2))
    (by
      apply AlgHom.ext
      intro x
      apply (unwrap (balanced W)).injective
      exact Prod.ext (W.toFrom_even (unwrap (balanced W) x).1)
        (W.cutBalanced.symm_apply_apply (unwrap (balanced W) x).2))

theorem even_odd (z : Total (balanced W)) :
    unwrap (cut W) (algebraEquiv W z) =
      (W.fromWords.even (unwrap (balanced W) z).1, W.cutBalanced (unwrap (balanced W) z).2) := rfl

theorem over (z : Total (balanced W)) :
    quotient (cut W) (algebraEquiv W z) = W.cutH0 (quotient (balanced W) z) := rfl

variable [Nontrivial W.words.fragment.H0]

theorem cut_nontrivial : Nontrivial W.cutModel.fragment.H0 := W.cutH0.injective.nontrivial

def cutChart : Chart k W.cutModel.even W.cutModel.fragment.D :=
  letI := cut_nontrivial W
  Kernel.original (cut W)

def cutSide : DGSide (target (cut W) (cutChart W)) (Total (cut W)) := side (cut W) (cutChart W)

theorem differential (z : Total (balanced W)) :
    algebraEquiv W ((Kernel.algebra (balanced W)).dQ z) =
      (cutSide W).dQ (algebraEquiv W z) := onTotal_d W.fromWords.strict (Kernel.original (balanced W)) (cutChart W) z

theorem strict_quasi :
    Function.Bijective (Unary.onH ((Kernel.eModel (balanced W)).d₁_unary
      (Kernel.qModel (balanced W)) (Kernel.strict (balanced W)).amap)) :=
  Kernel.strict_quasi (balanced W)

theorem computed (u : (balanced W).Choice) :
    let s := Kernel.chosen (balanced W)
    let a := Kernel.actions s
    let p := Kernel.coefficients s
    a.kappa (minimal p s) = -a.kappa (p.cycle u) ∧
      (a.kappa (minimal p s) = 0 ↔ (balanced W).cls s u = 0) :=
  intrinsic_computation (Kernel.chosen (balanced W)) u

#print axioms algebraEquiv
#print axioms differential
#print axioms strict_quasi
#print axioms computed
end Adjoined
end HigherReconstruction.PeifferBar

