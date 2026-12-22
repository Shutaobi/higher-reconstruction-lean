import HigherReconstruction.HQGenerator

/-!
# One folded comparison from the pinned generators and the IW actions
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

include inj roots cb euler base pin pin' in
theorem paired_pinned :
    ∃ (w : U.period.Target) (w' : V.period.Target)
      (γ : U.period.Target ≃ₐ[K] V.period.Target) (s : (Quot d)ˣ),
      U.Chosen w ∧ V.Chosen w' ∧
      (∀ a, γ (U.source.i a) = V.source.i ((compare c d).iso a)) ∧
      (∀ z, γ z ∈ V.source.B ↔ z ∈ U.source.B) ∧
      (∀ y, V.source.i s * y = y * V.source.i s) ∧
      ∀ z ∈ U.source.B, γ z = V.source.i s * (from_dualities f g).ψ z := by
  obtain ⟨⟨w,uw⟩,_,_⟩ := pin.chosen inj roots cb euler (dual f)
  obtain ⟨⟨w',uw'⟩,row,simple⟩ := pin'.chosen inj roots cb euler (dual g)
  obtain ⟨u⟩ := uw.1
  obtain ⟨u'⟩ := uw'.1
  obtain ⟨γ,even,odd,s,center,scalar⟩ :=
    folded_from_dualities f g (Odd.squares base) (dual g).scalar row simple u uw.2.2.1.le u'
  exact ⟨w,w',γ,s,uw,uw',even,odd,center,scalar⟩

#print axioms paired_pinned

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk

