import HigherReconstruction.DiagonalBRTVLiteralSignedShiftOtherQuotientRetract21
import HigherReconstruction.DiagonalBRTVLiteralEntryCokWeakSameBaseList21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftStableQuotients21

/-! The same S' is MCM (or zero) from an ordinary reverse extension
of the exact original j_Q. Use one actual base list on C_Σ and J';
transfer down the raw finite-middle defect, not via stable equivalence.
The extension v₀ is an input, not obtained by presuming S' is MCM. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShift_otherQuotientDepth_ofChosenDefect21
    (aAff : Affine F) (J' S' : Coh R) [Module.Projective R J'.M]
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M)
    (β : S'.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (t' : S'.M →ₗ[R] J'.M)
    (hDef : α.comp β - LinearMap.id = top.p.comp t')
    (d : ℕ) (hBase : Depth.AtLeast R R d) :
    Subsingleton S'.M ∨ Depth.AtLeast R S'.M d := by
  obtain ⟨l,hl,hm,hr⟩ := hBase
  have hSuspended : Depth.Weak (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M l :=
    literalEntryCokWeak_onSameBaseList21 s aAff (Factor.literalSuspendFactor31 Q.down) l hr.1
  letI : Module.Free R J'.M :=
    _root_.HigherReconstruction.FiniteQuotient.Recognition.Periodic.free_projective
  have hJ : Depth.Weak J'.M l := Depth.free l hr.1
  have hS : Depth.Weak S'.M l :=
    Depth.weak_of_two_term_retraction21 α β top.p t'
      (literalSignedShift_otherQuotientSplit_read21 s Q J' S' top α β t' hDef) l hSuspended hJ
  rcases subsingleton_or_nontrivial S'.M with hz | hN
  · exact Or.inl hz
  · letI := hN
    exact Or.inr ⟨l,hl,hm,Depth.Trace.regular_of_weak hm hS⟩

theorem literalSignedShift_otherQuotientDepth_ofSuppliedReverseExtension21
    (aAff : Affine F) (J' S' : Coh R) [Module.Projective R J'.M]
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (hv : ∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x)
    (d : ℕ) (hBase : Depth.AtLeast R R d) :
    Subsingleton S'.M ∨ Depth.AtLeast R S'.M d := by
  obtain ⟨_,_,α,β,_,t',_,_,_,_,hDef⟩ :=
    literalSignedShift_quotientsInverseModuloMiddles21 s Q aAff J' S' top v₀ hv
  exact literalSignedShift_otherQuotientDepth_ofChosenDefect21
    s Q aAff J' S' top α β t' hDef d hBase

#print axioms literalSignedShift_otherQuotientDepth_ofChosenDefect21
#print axioms literalSignedShift_otherQuotientDepth_ofSuppliedReverseExtension21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
