import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.OddRoofProbeDensity
import HigherReconstruction.OddRoofGridTest
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.DiscChart
open Finset Function
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {W n : ℕ}

def actualLiftedFixedPostBlock31 (F : ℕ→Module.End k (Arrays P))
    (T : Series P W) (p : Fin n→ℤ) (x : Fin n→LP k I) (s:Finset (Fin n)) : Arrays P :=
  let a:=Probe.typed p x
  Weight.χ k (Probe.output p s-1) • br P .fixed (Probe.output p s) (Probe.output p sᶜ)
    (F s.card (T.U (part a s))) (F (sᶜ).card (T.U (part a sᶜ)))

/-- The actual positive, uncurved shift in cochain degrees p-1. A contracted source pair
has length n-1, hence F(n-1) acts only after the ordinary source bracket and the n-1
Taylor component; the target bracket acts **after** the two independent lifts F_i,F_{n-i}. -/
def actualCompletedFixedDefect31 [CharZero k] (F : ℕ→Module.End k (Arrays P))
    (T : Series P W) (o : Weight.Labels I) (p : Fin n→ℤ) (x : Fin n→LP k I) : Arrays P :=
  let a:=Probe.typed p x
  (dAt P .fixed (Probe.output p univ) (F n (T.U (List.ofFn a)))+
    (2:k)⁻¹ • ∑s:Finset (Fin n),koszul a s • actualLiftedFixedPostBlock31 F T p x s) -
    F (n-1) (∑s:Finset (Fin n),koszul a s • T.incoming o (part a s) (part a sᶜ))

private theorem originalFixedPostIsMultilinearOnCompletedInputs31
    (F : ℕ→Module.End k (Arrays P)) (T:Series P W) (h:Probe.Whole T)
    (p:Fin n→ℤ) (x:Fin n→LP k I) (i:Fin n) (s:Finset (Fin n)) :
    Probe.Linear (fun y=>actualLiftedFixedPostBlock31 F T p (update x i y) s) := by
  simp only [actualLiftedFixedPostBlock31,br,← bracketL_eval]
  let B := bracketL (wt true P.g) (Probe.output p s) (Probe.output p sᶜ) (k:=k)
  apply Probe.Linear.scale
  by_cases e:i∈s
  · simp only [Probe.away x p (show i∉sᶜ from notMem_compl.mpr e)]
    exact ((h.one_block x p e).post (F s.card)).post
      (B.flip (F (sᶜ).card (T.U (part (Probe.typed p x) sᶜ))))
  · simp only [Probe.away x p e]
    exact ((h.one_block x p (mem_compl.mpr e)).post (F (sᶜ).card)).post
      (B (F s.card (T.U (part (Probe.typed p x) s))))

theorem originalFullDefectIsMultilinearOnCompletedInputs31 [CharZero k]
    (F : ℕ→Module.End k (Arrays P)) (T:Series P W) (h:Probe.Whole T)
    (o:Weight.Labels I) (p:Fin n→ℤ) (x:Fin n→LP k I) (i:Fin n) :
    Probe.Linear (fun y=>actualCompletedFixedDefect31 F T o p (update x i y)) := by
  simp only [actualCompletedFixedDefect31,Probe.fixed_sign]
  apply Probe.Linear.minus
  · apply Probe.Linear.plus
    · exact ((h.all x p i).post (F n)).post (dAt P .fixed (Probe.output p univ))
    · apply Probe.Linear.scale
      exact Probe.sum univ (fun s y=>koszul (Probe.typed p x) s • actualLiftedFixedPostBlock31 F T p (update x i y) s)
        (fun s=>(originalFixedPostIsMultilinearOnCompletedInputs31 F T h p x i s).scale _)
  · exact (Probe.sum univ (fun s y=>koszul (Probe.typed p x) s •
      T.incoming o (part (Probe.typed p (update x i y)) s) (part (Probe.typed p (update x i y)) sᶜ))
      (fun s=>(h.incoming o x p i s).scale _)).post (F (n-1))

/-- ALL coordinates get independent weight bounds; no concentration,
finite-word output, or bornological closure is assumed. -/
theorem originalFullDefectHasAdditiveWeightEstimate31 [CharZero k]
    (F:ℕ→Module.End k (Arrays P)) (T:Series P W) (o:Weight.Labels I)
    (hF:∀ (m:ℕ) (s a:ℤ) (v:Arrays P), v∈tail P .even (W:ℤ) s a → F m v∈tail P .fixed (W:ℤ) s a)
    (p b:Fin n→ℤ) (x:Fin n→LP k I) (h:Probe.Fits W p b x) :
    actualCompletedFixedDefect31 F T o p x ∈ tail P .fixed W (∑i,b i) (Probe.output p univ + 1) := by
  have e := tail_d P (hF n _ _ _ (T.estimate h.full))
  rw [Probe.total_grade] at e
  unfold actualCompletedFixedDefect31
  refine Submodule.sub_mem _ (Submodule.add_mem _ e (Submodule.smul_mem _ _ ?_))
    (hF (n-1) _ _ _ (Submodule.sum_mem _ fun s _=>Submodule.smul_mem _ _ (h.in_block T o s)))
  apply Submodule.sum_mem
  intro s _
  apply Submodule.smul_mem
  unfold actualLiftedFixedPostBlock31
  apply Submodule.smul_mem
  have l:=hF s.card _ _ _ (T.estimate (h.block s))
  have r:=hF (sᶜ).card _ _ _ (T.estimate (h.block sᶜ))
  rw [Probe.part_grade] at l r
  have lr:=tail_bracket P l r
  simpa only [Finset.sum_add_sum_compl,Probe.output_add] using lr

theorem originalBasisDetectsTheWholeCompletedOddCoderivation31 [CharZero k]
    (F:ℕ→Module.End k (Arrays P)) (T:Series P W) (o:Weight.Labels I)
    (hF:∀ (m:ℕ) (s a:ℤ) (v:Arrays P), v∈tail P .even (W:ℤ) s a → F m v∈tail P .fixed (W:ℤ) s a)
    (hT:Probe.Whole T) (hW:1<W)
    (p:Fin n→ℤ)
    (atoms:∀ (j:Fin n→Weight.Key I), (∀ i, Grid.deg (j i)=p i) →
      (∀i,1≤Weight.wt W (j i)) → actualCompletedFixedDefect31 F T o p (fun i=>Cut.keyAtom (j i) (1:k))=0)
    (x:Fin n→LP k I) (hx:∀i,x i∈Weight.Pos k I W (p i)) :
    actualCompletedFixedDefect31 F T o p x = 0 := by
  refine Cut.vanishes_on_tuples P W .fixed n p (Probe.output p univ+1)
    (actualCompletedFixedDefect31 F T o p) hW ?_ ?_ ?_ x hx
  · intro v _ i a c _ _
    exact (originalFullDefectIsMultilinearOnCompletedInputs31 F T hT o p v i).add a c
  · intro v hv i r a hr ha
    let b : Fin n→ℤ:=fun j=>if j=i then r else 1
    have fit : Probe.Fits W p b (update v i a) := by
      intro j
      by_cases e:j=i
      · subst j
        rw [update_self]
        simpa only [b,if_true] using And.intro hr ha
      rw [update_of_ne e]
      simp only [b,if_neg e]
      exact ⟨le_rfl,hv j⟩
    apply tail_mono P _ (originalFullDefectHasAdditiveWeightEstimate31 F T o hF p b _ fit)
    have le := single_le_sum (f:=b) (fun j _=>le_trans zero_le_one (fit j).1) (mem_univ i)
    simpa only [b,if_true] using le
  · intro j c hp hj
    let v : Fin n→LP k I := fun i=>Cut.keyAtom (j i) (1:k)
    have z : actualCompletedFixedDefect31 F T o p v = 0 := atoms j hp hj
    have eq : (fun i=>Cut.keyAtom (j i) (c i))=fun i=>c i • v i :=
      funext fun i=>Grid.key_scale (j i) (c i)
    rw [eq]
    exact Probe.scaled (fun y i=>originalFullDefectIsMultilinearOnCompletedInputs31 F T hT o p y i) v z c

#print axioms originalFullDefectIsMultilinearOnCompletedInputs31
#print axioms originalFullDefectHasAdditiveWeightEstimate31
#print axioms originalBasisDetectsTheWholeCompletedOddCoderivation31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
end
