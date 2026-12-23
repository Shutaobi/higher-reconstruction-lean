import HigherReconstruction.HQPaired
import HigherReconstruction.D5GeoGradedPair

/-! Product exit of D92. Takes the two own-fold duals, not any cross-family
pairing. The correction is made at the original bivalent idempotent. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series Transfer
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Fibre.MF
attribute [local instance] Ordered.scalars tower disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
universe u
variable {K : Type u} [Field K] [CharZero K] {c d : K} {A A' L L' : AlgebraDG K}
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

theorem originalPinnedOwnDualProducts81 {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (U : Exhibit c L) (V : Exhibit d L') (u : U.Pinned) (v : V.Pinned)
    (f : Odd.Dual U.source) (g : Odd.Dual V.source)
    (b : Booth A L) (b' : Booth A' L') (h : A.Connective) (h' : A'.Connective) :
    ∃ (w : U.period.Target) (w' : V.period.Target)
      (γ : U.period.Target ≃ₐ[K] V.period.Target) (s : (Quot d)ˣ)
      (p : PeriodFold.Pair b b' U.period V.period U.label V.label (compare c d).iso),
      U.Chosen w ∧ V.Chosen w' ∧
      (∀ t, V.source.i s * t = t * V.source.i s) ∧
      (∀ z ∈ U.source.B, γ z = V.source.i s * (mixed f g).ψ z) ∧
      (∀ (n : ℤ) z, V.period.π n (p.whole.g n z) = γ (U.period.π n z)) := by
  obtain ⟨⟨w,hw⟩,_,_⟩ := u.chosen inj roots cb euler f
  obtain ⟨⟨w',hw'⟩,row,simple⟩ := v.chosen inj roots cb euler g
  obtain ⟨uw⟩ := hw.1
  obtain ⟨uw'⟩ := hw'.1
  obtain ⟨γ,even,odd,s,central,correct⟩ :=
    products (mixed f g) (Odd.squares base) g.scalar row simple uw hw.2.2.1.le uw'
  let p : PeriodFold.Pair b b' U.period V.period U.label V.label (compare c d).iso :=
    PeriodFold.Pair.ofMarked b b' h h' γ even odd
  exact ⟨w,w',γ,s,p,hw,hw',central,correct,(Lift.ofMarked (p:=U.period) (q:=V.period)
    (m:=U.label) (n:=V.label) (φ:=(compare c d).iso) γ even odd).commutes⟩

#print axioms originalPinnedOwnDualProducts81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
