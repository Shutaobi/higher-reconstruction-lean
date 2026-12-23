import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceBinary

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

def originalLHOnePhysical53 : Letters k F.frame.I →ₗ[k] Λ :=
  (originalEvenRead53 W).toLinearMap.comp ((basis W).ev.toLinearMap.comp (unary F.up.f))

private theorem rowsExt53 {I V : Type u} [AddCommGroup V] [Module k V]
    (l r : Letters k I →ₗ[k] V)
    (h : ∀ i, l (Finsupp.single i 1) = r (Finsupp.single i 1)) : l = r := by
  refine Finsupp.lhom_ext (φ := l) (ψ := r) ?_
  intro i c
  have hc : Finsupp.single i c = c • (Finsupp.single i (1:k)) := by simp
  calc
    l (Finsupp.single i c) = c • l (Finsupp.single i 1) := (congrArg l hc).trans (map_smul l c _)
    _ = c • r (Finsupp.single i 1) := congrArg (fun z : V => c • z) (h i)
    _ = r (Finsupp.single i c) := ((congrArg r hc).trans (map_smul r c _)).symm

/-- The two-letter component on arbitrary vectors of the *same* F, not a
chosen lift through bd. The single global minus is part of the desuspension. -/
def originalLHTwoPhysical53 : Letters k F.frame.I →ₗ[k] Letters k F.frame.I →ₗ[k] W.words.D := by
  let rr : Words k F.frame.I →ₗ[k] W.words.D :=
    W.words.π.comp (W.out1.comp ((basis W).ev.toLinearMap.comp (taylor F.up.f)))
  exact -(((LinearMap.mul k (Words k F.frame.I)).compl₁₂ letter letter).compr₂ rr)

theorem originalLHTwoPhysical_read53 (x y : Letters k F.frame.I) :
    originalLHTwoPhysical53 W F x y = -(W.words.π (W.out1 ((basis W).ev
      (taylor F.up.f (letter x * letter y))))) := rfl

theorem originalLHTwoPhysical_single53 (i j : F.frame.I) :
    originalLHTwoPhysical53 W F (Finsupp.single i 1) (Finsupp.single j 1) =
      -(W.words.π (W.out1 ((basis W).ev (F.up.f [i,j])))) := by
  rw [originalLHTwoPhysical_read53]
  have pair : (word [i] : Words k F.frame.I) * word [j] = word [i,j] :=
    (word_append [i] [j]).symm
  simp only [letter_single,one_smul,pair,taylor_word]

theorem originalLHTwoPhysical_unitL53 :
    originalLHTwoPhysical53 W F (Finsupp.single F.frame.unit 1) = 0 := by
  apply rowsExt53
  intro i
  change originalLHTwoPhysical53 W F (Finsupp.single F.frame.unit 1) (Finsupp.single i 1) = 0
  have e : F.up.f [F.frame.unit,i] = 0 :=
    F.up.strict.higher _ List.mem_cons_self (by simp)
  rw [originalLHTwoPhysical_single53,e,map_zero,map_zero,map_zero,neg_zero]

theorem originalLHTwoPhysical_unitR53 :
    (originalLHTwoPhysical53 W F).flip (Finsupp.single F.frame.unit 1) = 0 := by
  apply rowsExt53
  intro i
  change originalLHTwoPhysical53 W F (Finsupp.single i 1) (Finsupp.single F.frame.unit 1) = 0
  have e : F.up.f [i,F.frame.unit] = 0 := F.up.strict.higher _
    (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  rw [originalLHTwoPhysical_single53,e,map_zero,map_zero,map_zero,neg_zero]

def originalLHOrdinaryTwo53 :
    W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] W.words.D :=
  (originalLHTwoPhysical53 W F).compl₁₂ (originalLHEvenSource53 W F) (originalLHEvenSource53 W F)

theorem originalLHOrdinaryTwo_normL53 (a : W.words.fragment.H0) :
    originalLHOrdinaryTwo53 W F 1 a = 0 := by
  change originalLHTwoPhysical53 W F (originalLHEvenSource53 W F 1) (originalLHEvenSource53 W F a) = 0
  rw [originalLHEvenSource_one53,originalLHTwoPhysical_unitL53,LinearMap.zero_apply]

theorem originalLHOrdinaryTwo_normR53 (a : W.words.fragment.H0) :
    originalLHOrdinaryTwo53 W F a 1 = 0 := by
  change (originalLHTwoPhysical53 W F).flip (originalLHEvenSource53 W F 1) (originalLHEvenSource53 W F a) = 0
  rw [originalLHEvenSource_one53,originalLHTwoPhysical_unitR53,LinearMap.zero_apply]

#print axioms originalLHTwoPhysical_read53
#print axioms originalLHTwoPhysical_single53
#print axioms originalLHOrdinaryTwo_normL53
#print axioms originalLHOrdinaryTwo_normR53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end