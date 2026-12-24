import HigherReconstruction.PaperJoins.Sec033ActualEtaFreePolyvectorSourceProjection
import HigherReconstruction.PaperJoins.Sec033ActualEvenRelativeProjectionOnAllFilteredTails
import HigherReconstruction.OddRoofProbeDensity
import HigherReconstruction.OddRoofGridTest

/-! Extend a verified eta-free *literal* Taylor-row identity to the
actual complete selected series. The argument is precisely the already
verified finite-key density criterion, retaining original filtration
estimates. No continuity/finite support of source cochains is assumed. -/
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
set_option maxHeartbeats 1100000

/-- Same actual complete array, evaluated on the literal eta-free
linear projection of each source slot. -/
def etaFreeNativeCompleteValue33 (T : Series P W) (p : Fin n→ℤ) (x : Fin n→LP k I) : Arrays P :=
  T.U (List.ofFn (Probe.typed p (fun i => Weight.etaFreeProjection33 (x i))))

def etaFreeNativeCompleteDefect33 (T : Series P W) (p : Fin n→ℤ) (x : Fin n→LP k I) : Arrays P :=
  evenRelativeProjection33 (etaFreeNativeCompleteValue33 T p x) - etaFreeNativeCompleteValue33 T p x

omit [Fintype I] in
private theorem etaFree_mask_update33 (x : Fin n→LP k I) (i : Fin n) (y : LP k I) :
    (fun j => Weight.etaFreeProjection33 (update x i y j)) =
      update (fun j => Weight.etaFreeProjection33 (x j)) i (Weight.etaFreeProjection33 y) := by
  funext j
  by_cases e : j=i
  · subst j
    rw [update_self,update_self]
  · rw [update_of_ne e,update_of_ne e]

theorem etaFreeNativeCompleteDefect_linear33 (T : Series P W) (hT : Probe.Whole T)
    (p : Fin n→ℤ) (x : Fin n→LP k I) (i : Fin n) :
    Probe.Linear (fun y => etaFreeNativeCompleteDefect33 T p (update x i y)) := by
  let v : Fin n→LP k I := fun j => Weight.etaFreeProjection33 (x j)
  have h := (hT.all v p i).pre Weight.etaFreeProjection33
  have h' := (h.post evenRelativeProjection33).minus h
  simpa only [etaFreeNativeCompleteDefect33,etaFreeNativeCompleteValue33,etaFree_mask_update33,v] using h'

theorem etaFreeNativeCompleteDefect_estimate33 (T : Series P W) (p d : Fin n→ℤ)
    (x : Fin n→LP k I) (h : Probe.Fits W p d x) :
    etaFreeNativeCompleteDefect33 T p x ∈ tail P .even W (∑ i,d i) (Probe.output p univ) := by
  let v : Fin n→LP k I := fun j => Weight.etaFreeProjection33 (x j)
  have hv : Probe.Fits W p d v := fun i => ⟨(h i).1,Weight.etaFreeProjection_space33 (h i).2⟩
  have t := T.estimate hv.full
  rw [Probe.total_grade] at t
  change etaFreeNativeCompleteValue33 T p x ∈ tail P .even W (∑ i,d i) (Probe.output p univ) at t
  exact Submodule.sub_mem _ (evenRelativeProjection_tail33 P t) t

private theorem etaFreeNativeCompleteValue_zero_slot33 (T : Series P W) (hT : Probe.Whole T)
    (p : Fin n→ℤ) (x : Fin n→LP k I) (i : Fin n)
    (h : Weight.etaFreeProjection33 (x i) = 0) :
    etaFreeNativeCompleteValue33 T p x=0 := by
  let v : Fin n→LP k I := fun j => Weight.etaFreeProjection33 (x j)
  obtain ⟨M,hM⟩ := hT.all v p i
  have he : update v i 0 = v := by
    funext j
    by_cases e : j=i
    · subst j
      rw [update_self]
      exact h.symm
    · rw [update_of_ne e]
  have hz := hM 0
  change T.U (List.ofFn (Probe.typed p (update v i 0))) = M 0 at hz
  rw [he,map_zero] at hz
  exact hz

variable [CharZero k]

private theorem etaFreeNativeCompleteDefect_atoms33
    (hw : 1<W) (R : Grid.Table P) (g : Grid.Certified W R)
    (hR : ∀ j : Fin n→Weight.Key I,
      (∀ i, none ∉ (j i).s) → PeriodBalanced33 1 (R (List.ofFn j)))
    (p : Fin n→ℤ) (j : Fin n→Weight.Key I)
    (hp : ∀ i, Grid.deg (j i)=p i) (hj : ∀ i,1≤Weight.wt W (j i)) :
    etaFreeNativeCompleteDefect33 (Grid.series hw g) p (fun i=>Cut.keyAtom (j i) (1:k))=0 := by
  let x : Fin n→LP k I := fun i=>Cut.keyAtom (j i) (1:k)
  by_cases he : ∀ i,none ∉ (j i).s
  · have hmask : (fun i=>Weight.etaFreeProjection33 (x i))=x := by
      funext i
      exact (Weight.etaFreeProjection_keyAtom33 (j i) (1:k)).trans (if_neg (he i))
    have ha : Probe.typed p x = fun i=>Grid.atom k (j i) := by
      funext i
      change (p i,Cut.keyAtom (j i) (1:k)) = (Grid.deg (j i),Cut.keyAtom (j i) (1:k))
      rw [hp i]
    have good : Grid.Good W (List.ofFn j) := by
      intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact hj i
    have read : etaFreeNativeCompleteValue33 (Grid.series hw g) p x = R (List.ofFn j) := by
      unfold etaFreeNativeCompleteValue33
      rw [hmask,ha]
      have letters : Grid.letters k (List.ofFn j)=List.ofFn (fun i=>Grid.atom k (j i)) := by
        simp only [Grid.letters,List.map_ofFn,Function.comp_def]
      rw [←letters]
      exact Grid.recover hw g good
    unfold etaFreeNativeCompleteDefect33
    change evenRelativeProjection33 (etaFreeNativeCompleteValue33 (Grid.series hw g) p x) -
      etaFreeNativeCompleteValue33 (Grid.series hw g) p x=0
    rw [read,evenRelativeProjection_id33 (hR j he),sub_self]
  · push_neg at he
    obtain ⟨i,hi⟩ := he
    have hi0 : Weight.etaFreeProjection33 (x i)=0 :=
      (Weight.etaFreeProjection_keyAtom33 (j i) (1:k)).trans (if_pos hi)
    have e := etaFreeNativeCompleteValue_zero_slot33 _ (Probe.whole hw g) p x i hi0
    change evenRelativeProjection33 (etaFreeNativeCompleteValue33 _ p x) -
      etaFreeNativeCompleteValue33 _ p x=0
    rw [e,map_zero,sub_zero]

/-- Actual complete eta-free projected inputs, in every positive arity,
give truly balanced arrays. The only table hypothesis is the original
eta-free key identity accepted by the physical graph proof. -/
theorem originalCompleteEtaFreeNativeBalancedOfKeyRows33
    (hw : 1<W) (R : Grid.Table P) (g : Grid.Certified W R)
    (hR : ∀ j : Fin n→Weight.Key I,
       (∀ i, none ∉ (j i).s) → PeriodBalanced33 1 (R (List.ofFn j)))
    (p : Fin n→ℤ) (x : Fin n→LP k I) (hx : ∀ i,x i∈Weight.Pos k I W (p i)) :
    PeriodBalanced33 1 (etaFreeNativeCompleteValue33 (Grid.series hw g) p x) := by
  let T := Grid.series hw g
  have hT := Probe.whole hw g
  have hz : etaFreeNativeCompleteDefect33 T p x=0 := by
    refine Cut.vanishes_on_tuples P W .even n p (Probe.output p univ)
      (etaFreeNativeCompleteDefect33 T p) hw ?_ ?_ ?_ x hx
    · intro v _ i a c _ _
      exact (etaFreeNativeCompleteDefect_linear33 T hT p v i).add a c
    · intro v hv i r a hr ha
      let b : Fin n→ℤ := fun j=>if j=i then r else 1
      have fit : Probe.Fits W p b (update v i a) := by
        intro j
        by_cases e:j=i
        · subst j
          rw [update_self]
          simpa only [b,if_true] using And.intro hr ha
        rw [update_of_ne e]
        simp only [b,if_neg e]
        exact ⟨le_rfl,hv j⟩
      apply tail_mono P _ (etaFreeNativeCompleteDefect_estimate33 T p b _ fit)
      have le := single_le_sum (f:=b) (fun j _=>le_trans zero_le_one (fit j).1) (mem_univ i)
      simpa only [b,if_true] using le
    · intro j c hp hj
      let v : Fin n→LP k I := fun i=>Cut.keyAtom (j i) (1:k)
      have e : etaFreeNativeCompleteDefect33 T p v = 0 :=
        etaFreeNativeCompleteDefect_atoms33 hw R g hR p j hp hj
      have eq : (fun i=>Cut.keyAtom (j i) (c i))=fun i=>c i • v i :=
        funext fun i=>Grid.key_scale (j i) (c i)
      rw [eq]
      exact Probe.scaled (fun y i=>etaFreeNativeCompleteDefect_linear33 T hT p y i) v e c
  change evenRelativeProjection33 (etaFreeNativeCompleteValue33 T p x) -
    etaFreeNativeCompleteValue33 T p x=0 at hz
  have eq := sub_eq_zero.mp hz
  change evenRelativeProjection33 (etaFreeNativeCompleteValue33 T p x)=
    etaFreeNativeCompleteValue33 T p x at eq
  rw [← eq]
  exact evenRelativeProjection_balanced33 _

omit [CharZero k] in
/-- Remove the coordinate projection when the actual given source values
already belong to the eta-free subalgebra. -/
theorem etaFreeCompleteValue_identity33 (T : Series P W) (p : Fin n→ℤ) (x : Fin n→LP k I)
    (h : ∀ i,Weight.EtaFree33 (x i)) :
    etaFreeNativeCompleteValue33 T p x = T.U (List.ofFn (Probe.typed p x)) := by
  have e : (fun i=>Weight.etaFreeProjection33 (x i))=x :=
    funext fun i=>Weight.etaFreeProjection_id33 (h i)
  unfold etaFreeNativeCompleteValue33
  rw [e]

#print axioms etaFreeNativeCompleteDefect_linear33
#print axioms etaFreeNativeCompleteDefect_estimate33
#print axioms originalCompleteEtaFreeNativeBalancedOfKeyRows33
#print axioms etaFreeCompleteValue_identity33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
