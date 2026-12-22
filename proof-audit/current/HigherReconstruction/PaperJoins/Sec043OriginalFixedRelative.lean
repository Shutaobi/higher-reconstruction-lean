import HigherReconstruction.PaperJoins.Sec043OriginalGood0Ingress
import HigherReconstruction.HHRebaseIntrinsic
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress

open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.HHBarMap.DGSide

universe u
variable {k : Type u} [Field k]

/-- A fixed minimal comparison identifies the native zero-letter read if and
only if the given projection actually presents the target's H^0. -/
theorem coordinates_iff_original
    {I J R Λ : Type u} [Ring R] [Algebra k R] [Ring Λ] [Algebra k Λ]
    {E : Model k I R} {U : Model k J R} (S : DGSide U Λ)
    (t : Transition E U) (hm : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary U t.amap))) :
    Function.Bijective E.zeroCoordinates ↔ HHSemi.Presents S := by
  refine ⟨HHSemi.presents_minimal S t hm qi, ?_⟩
  intro pres
  obtain ⟨T⟩ := t.split hm (unaryQuasi t hm qi)
  constructor
  · apply (injective_iff_map_eq_zero E.zeroCoordinates).mpr
    intro x hx
    have hw : S.unsuspend (unary t.f x.val) ∈ S.weight 0 := by
      apply S.weight_vec
      intro a ha
      have h := t.iGrade.pure ((E.mem_zeroLetters _).mp x.property) a ha
      omega
    have pz : S.π (S.unsuspend (unary t.f x.val)) = 0 :=
      (S.proj _).trans ((transition_proj t x.val).trans hx)
    obtain ⟨v,_,eqv⟩ := pres.ker ⟨_,hw⟩ pz
    let w := S.unsuspend.symm v
    have sw : S.unsuspend w = v := S.unsuspend.apply_symm_apply _
    have e : -(U.d₁ w) = unary t.f x.val := by
      apply S.unsuspend.injective
      rw [map_neg, ← S.dQ_apply, sw]
      exact eqv
    apply Subtype.ext
    change x.val = 0
    calc
      x.val = T.r (unary t.f x.val) := (T.ri x.val).symm
      _ = T.r (-(U.d₁ w)) := congrArg T.r e.symm
      _ = 0 := by rw [map_neg, T.rb, neg_zero]
  · intro r
    obtain ⟨a,ha⟩ := pres.surj r
    let y := S.unsuspend.symm a.val
    have sy : S.unsuspend y = a.val := S.unsuspend.apply_symm_apply _
    have hy : ∀ j ∈ y.support, U.g j = -1 :=
      S.pure_desuspension (i:=0) (x:=a.val) a.property
    have ca : S.dQ a.val = 0 :=
      S.degreeZero_cycle (⟨a.val,a.property⟩ : S.degreeZero)
    have dy : U.d₁ y = 0 := by
      apply S.unsuspend.injective
      have e := S.dQ_apply y
      rw [sy,ca] at e
      rw [map_zero]
      exact neg_eq_zero.mp e.symm
    have dh := T.dh y
    rw [dy,map_zero,add_zero] at dh
    have ph : U.proj (U.d₁ (T.h y)) = 0 := by
      have e := S.π_dQ (S.unsuspend (T.h y))
      rw [S.dQ_apply,map_neg,S.proj] at e
      exact neg_eq_zero.mp e
    rw [dh,map_sub,transition_proj] at ph
    have hr : T.r y ∈ E.zeroLetters := by
      apply (E.mem_zeroLetters _).mpr
      intro j hj
      simpa only [add_zero] using T.rGrade.pure hy j hj
    refine ⟨⟨T.r y,hr⟩,?_⟩
    change E.proj (T.r y) = r
    exact (sub_eq_zero.mp ph).symm.trans
      ((S.proj y).symm.trans ((congrArg S.π sy).trans ha))

variable (X : Negative k)

theorem quotientPresents (B : HomBasis X.D) :
    HHSemi.Presents (B.presentation (canonicalAug X)) := by
  constructor
  · intro r
    obtain ⟨z,hz⟩ := (baseLabel_bijective X).2 r
    obtain ⟨x,rfl⟩ := (At.boundaries X.D.W X.D.d 0).mkQ_surjective z
    refine ⟨⟨x.val,(B.weight_eq (canonicalAug X) 0).ge x.property.1⟩,?_⟩
    exact hz
  · intro x hx
    have hw : x.val ∈ X.D.W 0 := (B.weight_eq (canonicalAug X) 0).le x.property
    have hπ : X.projCut 0 x.val = 0 := hx
    obtain ⟨v,hv,e⟩ := (X.projCut_at 0 hw).mp hπ
    refine ⟨v,(B.weight_eq (canonicalAug X) (-1)).ge hv,?_⟩
    exact (DFunLike.congr_fun (B.dQ_eq (canonicalAug X)) v).trans e

abbrev originalWordModel [Nontrivial X.D.T] :=
  (HomBasis.choose X.D).model (canonicalAug X)
abbrev originalDGSide [Nontrivial X.D.T] :=
  (HomBasis.choose X.D).presentation (canonicalAug X)

theorem originalCoordinates [Nontrivial X.D.T]
    {I : Type u} {E : Model k I (X.Trunc 0)} (t : Transition E (originalWordModel X))
    (m : ∀ a, E.m [a] = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary (originalWordModel X) t.amap))) :
    Function.Bijective E.zeroCoordinates :=
  (coordinates_iff_original (originalDGSide X) t (Cut.minUnary m) qi).mpr
    (quotientPresents X (HomBasis.choose X.D))

/-- Relative finite Postnikov determination on two original nonpositive dg
algebras. No extra H^0-coordinate, comparison matrix, or extension is given. -/
theorem relativePostnikov (Y : Negative k) [Nontrivial X.D.T] [Nontrivial Y.D.T]
    {I J : Type u} {E : Model k I (X.Trunc 0)} {F : Model k J (Y.Trunc 0)}
    (t : Transition E (originalWordModel X)) (s : Transition F (originalWordModel Y))
    (m : ∀ a, E.m [a] = 0) (n : ∀ b, F.m [b] = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary (originalWordModel X) t.amap)))
    (qi' : Function.Bijective (Unary.onH (F.d₁_unary (originalWordModel Y) s.amap)))
    (d : ℤ) (hd : 2 ≤ d)
    (fg : ∀ i : ℤ, i < 0 → Module.Finite (X.Trunc 0)
      ((HHSemi.presents_minimal (originalDGSide X) t (Cut.minUnary m) qi
        (originalCoordinates X t m qi)).Graded i))
    (fg' : ∀ i : ℤ, i < 0 → Module.Finite (Y.Trunc 0)
      ((HHSemi.presents_minimal (originalDGSide Y) s (Cut.minUnary n) qi'
        (originalCoordinates Y s n qi')).Graded i))
    (above : Intrinsic.Above (originalDGSide X) d) (above' : Intrinsic.Above (originalDGSide Y) d)
    (roots : Block.RootCondition k)
    (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z (X.Trunc 0)]
    [IsScalarTower k Z (X.Trunc 0)] [IsNoetherianRing Z] [Module.Finite Z (X.Trunc 0)]
    [IsLocalRing Z] [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (a : Arrow (Cut.model E m (show 1-d ≤ -1 by omega)) (Cut.model F n (show 1-d ≤ -1 by omega)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f)) :
    let cx := originalCoordinates X t m qi
    let cy := originalCoordinates Y s n qi'
    let h₁ := HHSemi.presents_minimal (originalDGSide X) t (Cut.minUnary m) qi cx
    let h₂ := HHSemi.presents_minimal (originalDGSide Y) s (Cut.minUnary n) qi' cy
    let h : 1-d ≤ -1 := by omega
    let φ := stagePhi m n h a cx cy iso
    (Extension φ m n h a ↔ Matches φ (originalDGSide X) (originalDGSide Y) d) ∧
    (Matches φ (originalDGSide X) (originalDGSide Y) d ↔ heads φ h₁ h₂ (1-d)) ∧
    (heads φ h₁ h₂ (1-d) ↔ Extension φ m n h a) ∧
    (layers φ h₁ h₂ (1-d) ↔ Extension φ m n h a) :=
  Rebase.postnikov (k:=k) (R:=X.Trunc 0) (S:=Y.Trunc 0) (M:=E) (N:=F)
    (P₁:=originalDGSide X) (P₂:=originalDGSide Y)
    (t:=t) (s:=s) (qi:=qi) (qi':=qi') (m:=m) (n:=n) (d:=d) (hd:=hd)
    (coords:=originalCoordinates X t m qi) (coords':=originalCoordinates Y s n qi')
    (fg:=fg) (fg':=fg') (above:=above) (above':=above') (roots:=roots) (Z:=Z)
    (residue:=residue) a z iso

#print axioms coordinates_iff_original
#print axioms quotientPresents
#print axioms originalCoordinates
#print axioms relativePostnikov
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
