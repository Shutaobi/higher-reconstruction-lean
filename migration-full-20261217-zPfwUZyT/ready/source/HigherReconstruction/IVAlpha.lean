import HigherReconstruction.IQDual
import HigherReconstruction.D5GeoAdjoinedMark

/-!
# The temporary ordinary label is forced by the chosen arrow and the MF path, not prescribed
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000

open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)



namespace Alignment

section
variable {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {D : AlgebraDG k} (s : Mark D A) (t : Mark D B)

def between : A ≃ₐ[k] B :=
  AlgEquiv.ofLinearEquiv (s.label.symm.trans t.label)
    (by
      rw [LinearEquiv.trans_apply,← s.one,LinearEquiv.symm_apply_apply,t.one])
    (by
      intro a b
      obtain ⟨x,rfl⟩ := s.label.surjective a
      obtain ⟨y,rfl⟩ := s.label.surjective b
      rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
        ← Graded.mark_mul s,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply,Graded.mark_mul])

theorem between_apply (x : COS.H D 0) : between s t (s.label x) = t.label x :=
  congrArg t.label (s.label.symm_apply_apply x)
end

variable {R : Type u} [Ring R] [Algebra k R] {L : AlgebraDG k}
  (b : Booth (full W) L) (m : Mark L R)

def alpha : W.words.fragment.H0 ≃ₐ[k] R :=
  between (adjoined W AlgEquiv.refl) (Along.source b m)

theorem alpha_apply (x : COS.H (full W) 0) :
    alpha W b m (fullH0 W x) = m.label (b.xi.onH 0 x) :=
  between_apply (adjoined W AlgEquiv.refl) (Along.source b m) x

theorem unique (β : W.words.fragment.H0 ≃ₐ[k] R)
    (h : ∀ x, β (fullH0 W x) = m.label (b.xi.onH 0 x)) : β = alpha W b m := by
  apply AlgEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (fullH0 W).surjective y
  exact (h x).trans (alpha_apply W b m x).symm

theorem alpha_on_block (x : Λ) :
    alpha W b m (W.words.fragment.q x) =
      m.label (b.xi.onH 0 (cls (full W) 0 (BarRead.coeff W x))) :=
  (congrArg (alpha W b m) (BarRead.coeff_mk W x).symm).trans (alpha_apply W b m _)

#print axioms between
#print axioms alpha
#print axioms alpha_apply
#print axioms unique
#print axioms alpha_on_block
end Alignment

end HigherReconstruction.PeifferBar.Adjoined.Modifying

