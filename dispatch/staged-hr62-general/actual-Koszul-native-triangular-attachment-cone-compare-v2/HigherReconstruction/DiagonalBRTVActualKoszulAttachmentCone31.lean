import HigherReconstruction.DiagonalBRTVActualKoszulAttachmentAug31
import HigherReconstruction.DiagonalBRTVActualKoszulConeCohZero31

/-! The cone of the actual extended augmentation is the same
three-column chain complex as Cone(b) after associating the
product and negating only the third coordinate. No abstract
octahedral choice or quotient theorem enters this readback. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B E : KoszulBounded31 F} {f : A ⟶ B} (b : E ⟶ nativeKoszulCone31 f)

def nativeKoszulAttConeApp31 (i : ℤ) :
    (nativeKoszulCone31 (nativeKoszulAttAug31 b)).base.cochain.X i →ₗ[P k I]
      (nativeKoszulCone31 b).base.cochain.X i :=
  ((LinearMap.fst _ _ _).prod ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))).prod
    (-((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)))

theorem nativeKoszulAttConeApp_read31 (i : ℤ)
    (x : (nativeKoszulCone31 (nativeKoszulAttAug31 b)).base.cochain.X i) :
    nativeKoszulAttConeApp31 b i x = ((x.1,x.2.1),-x.2.2) := rfl

theorem nativeKoszulAttConeApp_bijective31 (i : ℤ) :
    Function.Bijective (nativeKoszulAttConeApp31 b i) := by
  constructor
  · rintro ⟨a,c,d⟩ ⟨a',c',d'⟩ h
    have h₀ : (a,c)=(a',c') := congrArg Prod.fst h
    have h₁ : -d = -d' := congrArg Prod.snd h
    have ha : a=a' :=
      congrArg (fun z : B.base.cochain.X i × A.base.cochain.X (i+1) => z.1) h₀
    have hc : c=c' :=
      congrArg (fun z : B.base.cochain.X i × A.base.cochain.X (i+1) => z.2) h₀
    have hd : d=d' := by
      have h₂ := congrArg (fun x : E.base.cochain.X (i+1) => -x) h₁
      simpa only [neg_neg] using h₂
    change (a,(c,d))=(a',(c',d'))
    exact Prod.ext ha (Prod.ext hc hd)
  · rintro ⟨⟨a,c⟩,d⟩
    refine ⟨(a,c,-d),?_⟩
    change ((a,c),-(-d)) = ((a,c),d)
    rw [neg_neg]

def nativeKoszulAttConeChain31 :
    Chain (nativeKoszulCone31 (nativeKoszulAttAug31 b)).base.cochain
      (nativeKoszulCone31 b).base.cochain where
  app := nativeKoszulAttConeApp31 b
  comm i x := by
    apply Prod.ext
    · apply Prod.ext
      · change B.base.cochain.d i x.1 +
            f.val.app (i+1) x.2.1 + nativeKoszulAttFirst31 b (i+1) (-x.2.2) =
          B.base.cochain.d i x.1 +
            (f.val.app (i+1) x.2.1 - nativeKoszulAttFirst31 b (i+1) x.2.2)
        rw [map_neg,sub_eq_add_neg,add_assoc]
      · change -A.base.cochain.d (i+1) x.2.1 +
          nativeKoszulAttSecond31 b (i+1) (-x.2.2) =
          -(A.base.cochain.d (i+1) x.2.1 + nativeKoszulAttSecond31 b (i+1) x.2.2)
        rw [map_neg,neg_add]
    · change -E.base.cochain.d (i+1) (-x.2.2) = -(-E.base.cochain.d (i+1) x.2.2)
      rw [map_neg]

theorem nativeKoszulAttCone_cohZero31 (n : ℤ) (h : NativeKoszulCohZeroAt31 (nativeKoszulCone31 b) n) :
    NativeKoszulCohZeroAt31 (nativeKoszulCone31 (nativeKoszulAttAug31 b)) n := by
  intro x hx
  let g := nativeKoszulAttConeChain31 b
  have h₀ : (nativeKoszulCone31 b).base.cochain.d (n+1) (g.app (n+1) x) = 0 := by
    rw [g.comm,hx,map_zero]
  obtain ⟨y,hy⟩ := h (g.app (n+1) x) h₀
  obtain ⟨z,hz⟩ := (nativeKoszulAttConeApp_bijective31 b n).2 y
  refine ⟨z,(nativeKoszulAttConeApp_bijective31 b (n+1)).1 ?_⟩
  change g.app (n+1) ((nativeKoszulCone31 (nativeKoszulAttAug31 b)).base.cochain.d n z) =
    g.app (n+1) x
  rw [← g.comm]
  exact (congrArg ((nativeKoszulCone31 b).base.cochain.d n) hz).trans hy

#print axioms nativeKoszulAttConeApp_bijective31
#print axioms nativeKoszulAttConeChain31
#print axioms nativeKoszulAttCone_cohZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
