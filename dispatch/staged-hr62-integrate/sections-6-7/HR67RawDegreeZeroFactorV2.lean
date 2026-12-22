import HigherReconstruction.UBEndpoint
import HigherReconstruction.UBChange
import HigherReconstruction.UBMorph
import HigherReconstruction.JTSingle

/-! A provided continuous graded Raw arrow into a degree-zero endpoint
factors through the true degree-zero projection on the entire original
product. This uses preduality, not a finite sum of homogeneous inputs. -/
noncomputable section
namespace HigherReconstruction.PCDual.Unbounded
open CompletedFiltration PCTensor Ordinary Joint
universe u
variable {k : Type u} [Field k] {S T : PC k}

theorem rawArrow_factors_degreeZero (hT : Single T.space.data 0)
    (F : (Raw.forget T).data.Hom (Raw.forget S).data) (x : Dual k S.space.V) :
    F.f.f (transpose (S.space.data.proj 0) x) = F.f.f x := by
  obtain ⟨g,hg⟩ := discrete_of_continuous F.f F.cont
  have hmap : F.f.f = g.pc.f := by rw [hg]
  rw [hmap]
  apply LinearMap.ext
  intro z
  change x (S.space.data.proj 0 (g.f z)) = x (g.f z)
  have hz : T.space.data.proj 0 z = z := by
    apply separated (k:=k)
    intro l
    exact (T.space.data.pc_mem.mp (hT l) z).symm
  have he : g.f (T.space.data.proj 0 z) = S.space.data.proj 0 (g.f z) :=
    g.proj_comm 0 z
  rw [hz] at he
  exact congrArg x he.symm

#print axioms rawArrow_factors_degreeZero
end HigherReconstruction.PCDual.Unbounded
end
