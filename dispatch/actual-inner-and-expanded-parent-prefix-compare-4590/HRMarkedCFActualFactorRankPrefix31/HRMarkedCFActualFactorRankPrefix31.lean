import HigherReconstruction.HRMarkedCFOriginalS2ActualBlockPrefixIndex31

/-! The actual child tensor prefix is the sum of the prior labelled
vertices, including the zero-aerial ground factor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration Motion.Stokes.Configuration.OrderingSign
open RealFace
open scoped Classical

def cfActualFactorRank31 {a n : ℕ} (v : Fin a ⊕ Fin n) : ℕ :=
  ((finSumFinEquiv (m:=a) (n:=n)) v).val

theorem cfActualFactorRankPrefix31 {a n : ℕ} (d : Fin a ⊕ Fin n → ℤ) (v : Fin a ⊕ Fin n) :
    cfActualRankPrefix31 cfActualFactorRank31 d v =
      (((cfActualFactorVertices31 a n).take (cfActualFactorRank31 v)).map d).sum := by
  let l := cfActualFactorVertices31 a n
  have hs : l.Pairwise (fun x y => cfActualFactorRank31 x < cfActualFactorRank31 y) := by
    change (cfActualFactorVertices31 a n).Pairwise _
    rw [cfActualFactorVertices_index31]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj he
    simp only [List.getElem_ofFn,cfActualFactorRank31,Equiv.apply_symm_apply]
    exact he
  have hu : l.toFinset = Finset.univ := by
    ext x
    simp [l,cfActualFactorVertices_mem31 x]
  have he : l = l.take (cfActualFactorRank31 v)++v::l.drop (cfActualFactorRank31 v+1) :=
    cfActualFactorVertices_split31 v
  exact cfActualRankPrefix_of_split31 _ d _ _ v (he ▸ hs)
    (he ▸ cfActualFactorVertices_nodup31 a n) (he ▸ hu)

#print axioms cfActualFactorRankPrefix31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
