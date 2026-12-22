import HigherReconstruction.PeifferSingularSupport
import HigherReconstruction.PeifferNodeIdeal

/-! # Actual freeness away from the fixed locus
The displayed basis over each localization is a/1 or b/1. The
argument works with zero divisors too: no cancellation is needed.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u

theorem free_when_rank_one {D G : Type u} [CommRing D] [AddCommGroup G] [Module D G]
    (S : Submonoid D) (x : G) (f : G →ₗ[D] D)
    (hx : f x ∈ S) (h : ∀ y, f y • x = f x • y) :
    Module.Free (Localization S) (LocalizedModule S G) := by
  let t : S := ⟨f x,hx⟩
  let g := LinearMap.toSpanSingleton (Localization S) (LocalizedModule S G)
    (LocalizedModule.mk x (1:S))
  have e (a : D) (s : S) :
      g (Localization.mk a s) = LocalizedModule.mk (a • x) s := by
    change Localization.mk a s • LocalizedModule.mk x (1:S) = _
    rw [LocalizedModule.mk_smul_mk,mul_one]
  have inj : Function.Injective g := by
    intro a b
    induction a,b using Localization.induction_on₂ with
    | _ a b =>
      intro he
      rw [e,e,LocalizedModule.mk_eq] at he
      obtain ⟨u,hu⟩ := he
      have hf := congrArg f hu
      simp only [Submonoid.smul_def,map_smul,smul_eq_mul] at hf
      rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
      refine ⟨u*t,?_⟩
      change (u.val*(f x)) * (b.2.val*a.1) = (u.val*(f x)) * (a.2.val*b.1)
      calc
        _ = u.val*(b.2.val*(a.1*f x)) := by ac_rfl
        _ = u.val*(a.2.val*(b.1*f x)) := hf
        _ = _ := by ac_rfl
  have surj : Function.Surjective g := by
    intro y
    induction y using LocalizedModule.induction_on with
    | _ y s =>
      refine ⟨Localization.mk (f y) (t*s),?_⟩
      rw [e,h]
      exact LocalizedModule.mk_cancel_common_left t s y
  exact Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨inj,surj⟩)

namespace Reflection
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)

def byAnti (q : r.anti) : r.anti →ₗ[r.base] r.base where
  toFun x := ⟨q.val*x.val,r.even_product (r.skew q) (r.skew x)⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_left_comm _ _ _)

theorem loc (P : Ideal r.base) [P.IsPrime] (q : r.anti)
    (h : r.byAnti q q ∉ P) :
    Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl r.anti) := by
  apply free_when_rank_one P.primeCompl q (r.byAnti q) h
  intro y
  apply Subtype.ext
  change q.val*y.val*q.val = q.val*q.val*y.val
  ac_rfl

def singular : Set (Ideal r.base) := {P | r.u ∈ P ∧ r.v ∈ P}

theorem locally : FiniteQuotient.FreeOff r.anti r.singular := by
  intro P _ h
  by_cases hu : r.u ∈ P
  · exact r.loc P r.B (fun hv => h ⟨hu,hv⟩)
  · exact r.loc P r.A hu

#print axioms locally
end Reflection
end HigherReconstruction.ResidueDual.Node

