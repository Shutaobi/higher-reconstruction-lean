import HigherReconstruction.HHBCKChange

/-! Equation (4.2) at the level of the actual Hom sets in the genuine
localization. This version deliberately needs no ambient additivity,
and hence suffices by itself for the high-Ext vanishing argument. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory HHArityCone
universe u
variable {k A B R Q S T : Type u} [Field k] [Ring R] [Algebra k R]
    [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    {M : Model k A R} {N : Model k B R} (P : DGSide N Q)
    (U : RightAct k R S) (W : RightAct k R T)

abbrev Ext (p : ℤ) :=
  (L P).obj (concentratedObj P U) ⟶ (L P).obj (shiftObj P W p)

variable {P U}
def fromResolution {Y : Resolution P U} (hY : iSupIndep Y.dg.weight) (p : ℤ) :
    ResolvedH Y W p ≃ Ext P U W p :=
  (cohomToDerived (W:=W) Y hY (p-1)).trans (Iso.homCongr (Iso.refl _)
    (eqToIso (congrArg (fun n => (L P).obj (shiftObj P W n)) (sub_add_cancel p 1))))

theorem resolution_change {Y Z : Resolution P U}
    (hY : iSupIndep Y.dg.weight) (hZ : iSupIndep Z.dg.weight) (p : ℤ)
    (x : ResolvedH Z W p) :
    fromResolution W hY p (transitionLinear Z Y W p x) = fromResolution W hZ p x := by
  have e {D₀ : Resolution P U} (h : iSupIndep D₀.dg.weight) (z : ResolvedH D₀ W p) :
      cohomToDerived (W:=W) D₀ h (p-1) z = readFraction h W (p-1) z :=
    localized_read_value D₀ h _ (resolution_read D₀ h _) (cohomToK (W:=W) D₀ h _ z)
  rw [transitionLinear_apply Z Y W p (Resolution.compare Y Z)]
  unfold fromResolution
  rw [Equiv.trans_apply,Equiv.trans_apply,e,e,readFraction_change hY hZ]

variable (P U)

def fromNormal (p : ℤ) : NormalH P U W p ≃ Ext P U W p :=
  (linearNormalResolvedH P U W p).toEquiv.trans
    (fromResolution W (normal_indep P U) p)

def eq42 (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ) :
    HH M (homActions U W) p ≃ Ext P U W p :=
  (eq42ExtLinear (normalResolution P U) W t hm qi p).toEquiv.trans
    (fromResolution W (normal_indep P U) p)

theorem eq42_vanishing (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ) :
    Subsingleton (HH M (homActions U W) p) ↔ Subsingleton (Ext P U W p) := by
  let e := eq42 P U W t hm qi p
  exact ⟨fun h => ⟨fun a b => e.symm.injective (h.elim _ _)⟩,
    fun h => ⟨fun a b => e.injective (h.elim _ _)⟩⟩

#print axioms fromResolution
#print axioms resolution_change
#print axioms fromNormal
#print axioms eq42
#print axioms eq42_vanishing
end HigherReconstruction.HHBarMap.LiteralK
end
