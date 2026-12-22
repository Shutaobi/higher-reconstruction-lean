import HigherReconstruction.HRFormsSourceApply

/-! One marked slot and arbitrarily many unmarked slots. The direction
enters at total degree one and every unmarked atom at degree zero. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000
namespace Pieces

abbrev Marked (k I : Type) [Field k] [DecidableEq I] (W n : ℕ) := Seed k I W n 1
variable (T : Series P W)
def marked (a : Marked k I W n) (u : List (ZeroSeed k I W n)) :=
  Weight.χ k (block ((a.letter.1,(a.a:ℤ))::fe u)) •
    (eval T (a.letter::base u) ⊗ₜ[k] (a.ω.val * prod u))

def tagged (a : Marked k I W n) (z : Fin r → ZeroSeed k I W n) :
    ∀ i, Seed k I W n (firstSlot r i) :=
  Fin.cons (α:=fun i => Seed k I W n (firstSlot r i)) a z

omit [Fintype I] in
theorem tag_degree (a : Marked k I W n) (z : Fin r → ZeroSeed k I W n) :
    (∑ i, (tagged a z i).a) = a.a + extD (List.ofFn z) := by
  rw [Fin.sum_univ_succ,extD_fn]
  simp only [tagged,Fin.cons_zero,Fin.cons_succ]

theorem tag_value (a : Marked k I W n) (z : Fin r → ZeroSeed k I W n) :
    seedVal T (firstSlot r) (tagged a z) = marked T a (List.ofFn z) := by
  rw [seedVal,HRForms.atom,← block_crossing,profile,List.ofFn_succ,List.ofFn_succ,
    List.ofFn_succ,List.prod_cons,marked,fe,prod,base,List.map_ofFn,List.map_ofFn,List.map_ofFn]
  simp only [tagged,Fin.cons_zero,Fin.cons_succ]
  rfl

def markArgs (m : ℕ) (a : AllIn k I W m n 1) (z : Fin r → AllIn k I W m n 0) :
    ∀ i, AllIn k I W m n (firstSlot r i) :=
  Fin.cons (α:=fun i => AllIn k I W m n (firstSlot r i)) a z

omit [Fintype I] in
theorem tag_inputs (m : ℕ) (a : Marked k I W n) (z : Fin r → ZeroSeed k I W n) :
    markArgs m (a.liftAt m) (fun i => (z i).liftAt m) =
      fun i => (tagged a z i).liftAt m := by
  funext i
  cases i using Fin.cases <;> simp [markArgs,tagged]

variable [CharZero k]

def insertion (m f : ℕ) (a : Marked k I W n) (u : List (ZeroSeed k I W n)) :
    (hochOps P W).OL m n f :=
  if a.a + extD u = f then view P W m n (-(f:ℤ)+1+1) (marked T a u) else 0

theorem mark_eval (m f : ℕ) (a : Marked k I W n) (z : Fin r → ZeroSeed k I W n) :
    moveOutput P W m n (firstSlot_sum r f)
      (cutRow T (firstSlot r) (Nat.succ_pos r) m n f
        (markArgs m (a.liftAt m) (fun i => (z i).liftAt m))) =
    insertion T m f a (List.ofFn z) := by
  rw [tag_inputs,cut_seed,tag_degree,tag_value,insertion]
  split
  · exact move_view _ _
  · exact map_zero _

variable {j b : ℕ}
theorem derivative_one (o : Weight.Labels I) (x : (polyOps k o W).Zero n)
    (u : Fin j → ZeroSeed k I W n) (hu : Matches o x m b u) (hf : f≤b)
    (a : Marked k I W n) (r : ℕ) :
    derivative o T x m f r (Seed.presentOne o m a) =
      ∑ z : Fin r → Fin j, insertion T m f a (List.ofFn (u ∘ z)) := by
  let G := cutRow T (firstSlot r) (Nat.succ_pos r) m n f
  let A := a.liftAt m
  let U := ∑ i, (u i).liftAt m
  have he : G (markArgs m A (fun _ => baseInput o x m)) = G (markArgs m A (fun _ => U)) := by
    apply cut_congr_prefix
    intro i d hd
    cases i using Fin.cases
    · simp [markArgs]
    · simp only [markArgs,Fin.cons_succ]
      exact hu d (le_trans hd hf)
  have hs := (G.curryLeft A).map_sum (α:=fun _ => Fin j) (fun _ i => (u i).liftAt m)
  rw [derivative_at,Seed.mark_at]
  change moveOutput P W m n (firstSlot_sum r f) (G (markArgs m A (fun _ => baseInput o x m))) = _
  rw [he]
  change moveOutput P W m n (firstSlot_sum r f) (G.curryLeft A (fun _ => U)) = _
  rw [hs,map_sum]
  exact Finset.sum_congr rfl fun z _ => mark_eval T m f a (u ∘ z)

theorem derivative_congr (o : Weight.Labels I) (x : (polyOps k o W).Zero n) (m f r : ℕ)
    (a c : (polyOps k o W).AtOne m n) (h : ∀ i ≤ f, a i = c i) :
    derivative o T x m f r a = derivative o T x m f r c := by
  rw [derivative_at,derivative_at]
  apply congrArg
  apply cut_congr_prefix
  intro i d hd
  cases i using Fin.cases
  · simp only [Fin.cons_zero]
    exact congrArg ((polyOps k o W).regrade m n
      (show -(d:ℤ)+1+1 = (1-d)+1 by omega)) (h d hd)
  · simp only [Fin.cons_succ]

theorem derivative_unary (o : Weight.Labels I) (x : (polyOps k o W).Zero n)
    (u : Fin j → ZeroSeed k I W n) (hu : Matches o x m b u) (hf : f≤b) (r : ℕ) :
    derivative o T x m f r (unaryTerms x m) =
      ∑ i, ∑ z : Fin r → Fin j, insertion T m f (u i).step (List.ofFn (u ∘ z)) := by
  have he := derivative_congr T o x m f r (unaryTerms x m)
    (∑ i, Seed.presentOne o m (u i).step) (fun i hi => by
      rw [Finset.sum_apply]
      exact linear_matches o x u hu (le_trans hi hf))
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun i _ => derivative_one T o x u hu hf (u i).step r

theorem derivative_binary (o : Weight.Labels I) (x : (polyOps k o W).Zero n)
    (u : Fin j → ZeroSeed k I W n) (hu : Matches o x m b u) (hf : f≤b) (r : ℕ) :
    derivative o T x m f r (bracketTerms x m) =
      ∑ i, ∑ l, ∑ z : Fin r → Fin j,
        insertion T m f ((u i).join (u l) o) (List.ofFn (u ∘ z)) := by
  have he := derivative_congr T o x m f r (bracketTerms x m)
    (∑ i, ∑ l, Seed.presentOne o m ((u i).join (u l) o)) (fun i hi => by
      simp only [Finset.sum_apply]
      exact quadratic_matches o x u hu (le_trans hi hf))
  rw [he]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    derivative_one T o x u hu hf ((u i).join (u l) o) r

#print axioms derivative_congr
#print axioms derivative_unary
#print axioms derivative_binary

#print axioms tag_degree
#print axioms tag_value
#print axioms mark_eval
#print axioms derivative_one
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
