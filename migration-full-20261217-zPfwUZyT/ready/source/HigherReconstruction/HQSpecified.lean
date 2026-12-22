import HigherReconstruction.HQPaired

/-!
# The comparison using pinned lifts respects the specified degree-zero label
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular
open Ordered Odd ResidueDual ResidueDual.Series Transfer
attribute [local instance] Ordered.scalars tower
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
open HHPrimitive Simples Fibre.MF
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg
universe u
variable {K : Type u} [Field K] {c d : K} {A A' L L' : AlgebraDG K}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500




variable [CharZero K]
    {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (U : Exhibit c L) (V : Exhibit d L') (pin : U.Pinned) (pin' : V.Pinned)
    {C : ResidueDual.Chart K (Red K (Quot c))} {D : ResidueDual.Chart K (Red K (Quot d))}
    (f : ResidueDual.Chart.Duality (build (separated c)) C U.source.actions)
    (g : ResidueDual.Chart.Duality (build (separated d)) D V.source.actions)

variable (b : Booth A L) (b' : Booth A' L') (h : A.Connective) (h' : A'.Connective)
    (m : Mark A (Quot c)) (n : Mark A' (Quot d)) (o : U.Over b m) (o' : V.Over b' n)

include inj roots cb euler base pin pin' h h' o o' in
theorem graded_pinned :
    ∃ (w : U.period.Target) (w' : V.period.Target)
      (γ : U.period.Target ≃ₐ[K] V.period.Target) (s : (Quot d)ˣ)
      (p : PeriodFold.Pair b b' U.period V.period U.label V.label (compare c d).iso),
      U.Chosen w ∧ V.Chosen w' ∧
      (∀ a, γ (U.source.i a) = V.source.i ((compare c d).iso a)) ∧
      (∀ z, γ z ∈ V.source.B ↔ z ∈ U.source.B) ∧
      (∀ y, V.source.i s * y = y * V.source.i s) ∧
      (∀ z ∈ U.source.B, γ z = V.source.i s * (from_dualities f g).ψ z) ∧
      (∀ (i : ℤ) x, V.period.π i (p.whole.g i x) = γ (U.period.π i x)) ∧
      (∀ x, n.label (p.base.g 0 x)=(compare c d).iso (m.label x)) := by
  obtain ⟨w,w',γ,s,uw,uw',even,odd,center,scalar⟩ :=
    paired_pinned inj roots cb euler base U V pin pin' f g
  let p : PeriodFold.Pair b b' U.period V.period U.label V.label (compare c d).iso :=
    PeriodFold.Pair.ofMarked b b' h h' γ even odd
  exact ⟨w,w',γ,s,p,uw,uw',even,odd,center,scalar,
    (Lift.ofMarked γ even odd).commutes,U.specified b m V b' n o o' p⟩

#print axioms graded_pinned

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk

