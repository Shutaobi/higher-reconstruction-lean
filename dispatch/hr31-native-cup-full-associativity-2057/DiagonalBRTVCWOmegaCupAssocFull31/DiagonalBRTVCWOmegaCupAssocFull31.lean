import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocBoundedWhole31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalFullGenerators31

/-! Associativity on the three actual CW singular Hom direct limits.
The diagram is indexed by Nat, so the standard direct-limit
existence of one finite-stage representative applies. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier)
open BoundedSingularHom (Limit j)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem boundedCupFull_assoc_jjj31 (r s q : ℤ) (t uₒ v : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) :
    omegaFullDegree31 k A D (add_assoc r s q)
      (boundedCupFull31 k (r+s) q (boundedCupFull31 k r s (j k A B r t a) (j k B C s uₒ b))
        (j k C D q v c)) =
    boundedCupFull31 k r (s+q) (j k A B r t a)
      (boundedCupFull31 k s q (j k B C s uₒ b) (j k C D q v c)) := by
  simp only [boundedCupFull_j_j31,omegaFullDegree_j31]
  have h := congrArg (j k A D (r+(s+q)) (t+(uₒ+v))) (boundedCupStage_assoc31 k r s q t uₒ v a b c)
  change j k A D (r+(s+q)) (t+(uₒ+v))
    (cupStageRebase31 k (r+(s+q)) (Nat.add_assoc t uₒ v)
      (cast (congrArg (Carrier k A D ((t+uₒ)+v)) (add_assoc r s q))
        (boundedCupStage31 k (r+s) q (t+uₒ) v (boundedCupStage31 k r s t uₒ a b) c))) = _ at h
  rw [cupColimit_j_rebase31] at h
  exact h

theorem boundedCupFull_assoc31 (r s q : ℤ)
    (a : Limit k A B r) (b : Limit k B C s) (c : Limit k C D q) :
    omegaFullDegree31 k A D (add_assoc r s q)
      (boundedCupFull31 k (r+s) q (boundedCupFull31 k r s a b) c) =
    boundedCupFull31 k r (s+q) a (boundedCupFull31 k s q b c) := by
  obtain ⟨t,a₀,ha⟩ := Module.DirectLimit.exists_of a
  obtain ⟨uₒ,b₀,hb⟩ := Module.DirectLimit.exists_of b
  obtain ⟨v,c₀,hc⟩ := Module.DirectLimit.exists_of c
  have ha' : j k A B r t a₀ = a := ha
  have hb' : j k B C s uₒ b₀ = b := hb
  have hc' : j k C D q v c₀ = c := hc
  rw [← ha',← hb',← hc']
  exact boundedCupFull_assoc_jjj31 k r s q t uₒ v a₀ b₀ c₀

#print axioms boundedCupFull_assoc_jjj31
#print axioms boundedCupFull_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
