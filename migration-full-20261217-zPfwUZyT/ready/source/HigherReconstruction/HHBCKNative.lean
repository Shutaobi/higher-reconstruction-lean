import HigherReconstruction.HHBCKFractions
import HigherReconstruction.HHBCKRealization
import HigherReconstruction.HHBCKEquation
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.Localization.Linear

/-! The actual linear structure on the native localization is induced by
the proved left calculus of fractions. This yields the unqualified k-linear
form of §4.2 with no external realization or projective-replacement input. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory HHArityCone
universe u
variable {k A B R Q S T : Type u} [Field k] [Ring R] [Algebra k R]
    [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    {M : Model k A R} {N : Model k B R} {P : DGSide N Q} {U : RightAct k R S}
    (W : RightAct k R T)

/-- The chosen realization is the localization itself with its canonical
linear structure. Both functors are definitionally the identity. -/
abbrev nativeIdentity (P : DGSide N Q) : D P ≌ D P :=
  ⟨𝟭 _,𝟭 _,Iso.refl _,Iso.refl _,fun _ => Category.id_comp _⟩

def nativeRead {Y : Resolution P U} (hY : iSupIndep Y.dg.weight) (p : ℤ) :
    ResolvedH Y W p ≃ₗ[k] Ext P U W p :=
  realizedExt (nativeIdentity P) hY W p

theorem nativeRead_change {Y Z : Resolution P U}
    (hY : iSupIndep Y.dg.weight) (hZ : iSupIndep Z.dg.weight) (p : ℤ)
    (x : ResolvedH Z W p) :
    nativeRead W hY p (transitionLinear Z Y W p x) = nativeRead W hZ p x :=
  realizedExt_change (nativeIdentity P) hY hZ W p x

variable (P U)
def nativeBarExt (p : ℤ) :
    NormalH P U W p ≃ₗ[k] Ext P U W p :=
  (linearNormalResolvedH P U W p).trans (nativeRead W (normal_indep P U) p)

def eq42Linear (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ) :
    HH M (homActions U W) p ≃ₗ[k] Ext P U W p :=
  realizedHH (U:=U) (nativeIdentity P) W t hm qi p

theorem eq42Linear_resolution (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ)
    (Y : Resolution P U) (hy : iSupIndep Y.dg.weight) (x : HH M (homActions U W) p) :
    nativeRead W hy p (eq42ExtLinear Y W t hm qi p x) = eq42Linear P U W t hm qi p x :=
  realizedHH_resolution (nativeIdentity P) hy W t hm qi p x

theorem eq42Linear_apply (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ)
    (x : HH M (homActions U W) p) :
    eq42Linear P U W t hm qi p x =
      nativeBarExt P U W p (eq42LinearNormal P U W t hm qi p x) := by
  rw [nativeBarExt,LinearEquiv.trans_apply,
    ← eq42Linear_resolution P U W t hm qi p (normalResolution P U) (normal_indep P U),
    eq42ExtLinear,LinearEquiv.trans_apply,normalToResolved,LinearEquiv.trans_apply,transitionLinear_id]

theorem eq42Linear_pull (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ)
    (x : HH N (homActions U W) p) :
    eq42Linear P U W t hm qi p ((t.linearPullback (homActions U W)).onH (p-1) x) =
      nativeBarExt P U W p (barToNormal P U W p (linearEvalH U W N p x)) := by
  rw [eq42Linear_apply,eq42LinearNormal_pull]

#print axioms nativeIdentity
#print axioms nativeRead
#print axioms nativeRead_change
#print axioms nativeBarExt
#print axioms eq42Linear
#print axioms eq42Linear_resolution
#print axioms eq42Linear_apply
#print axioms eq42Linear_pull
end HigherReconstruction.HHBarMap.LiteralK
end
