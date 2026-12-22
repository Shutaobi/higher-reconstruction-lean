import HigherReconstruction.DiagonalBRTVLiteralGrSplitParityCoker21
import HigherReconstruction.FASequence

/-! Compare the kernels of two actual projective rows over the same
quotient. The returned stable retraction uses the same original
projective middle and exact factorization, not a triangle axiom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u

theorem literalSameTargetProjectiveSlices_kernelStableRetract21
    {R : Type u} [CommRing R] {A₀ J₀ A₁ J₁ S : Coh R}
    [Module.Projective R J₀.M] [Module.Projective R J₁.M]
    (top : Slice R A₀.M J₀.M S.M) (bot : Slice R A₁.M J₁.M S.M) :
    literalOriginalCokerStableRetract21 A₀ A₁ := by
  obtain ⟨u,hu⟩ := Module.projective_lifting_property bot.p top.p bot.onto
  obtain ⟨v,hv⟩ := Module.projective_lifting_property top.p bot.p top.onto
  have hu₀ (z : J₀.M) : bot.p (u z) = top.p z := LinearMap.congr_fun hu z
  have hv₀ (z : J₁.M) : top.p (v z) = bot.p z := LinearMap.congr_fun hv z
  obtain ⟨f,hf⟩ := bot.factor (u.comp top.i)
    (fun x => (hu₀ (top.i x)).trans (top.zero x))
  obtain ⟨g,hg⟩ := top.factor (v.comp bot.i)
    (fun x => (hv₀ (bot.i x)).trans (bot.zero x))
  let D : J₀.M →ₗ[R] J₀.M := v.comp u - LinearMap.id
  have hD (z : J₀.M) : top.p (D z) = 0 := by
    change top.p (v (u z) - z) = 0
    rw [map_sub,hv₀,hu₀,sub_self]
  obtain ⟨w,hw⟩ := top.factor D hD
  refine ⟨f,g,J₀,inferInstance,top.i,w,?_⟩
  apply LinearMap.ext
  intro x
  apply top.inj
  change top.i (g (f x) - x) = top.i (w (top.i x))
  calc
    _ = top.i (g (f x)) - top.i x := map_sub top.i (g (f x)) x
    _ = v (bot.i (f x)) - top.i x :=
      congrArg (fun y : J₀.M => y - top.i x) (hg (f x))
    _ = v (u (top.i x)) - top.i x :=
      congrArg (fun y : J₁.M => v y - top.i x) (hf x)
    _ = _ := (hw (top.i x)).symm

#print axioms literalSameTargetProjectiveSlices_kernelStableRetract21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
