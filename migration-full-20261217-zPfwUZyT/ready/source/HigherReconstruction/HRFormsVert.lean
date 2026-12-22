import HigherReconstruction.HRFormsPrefix
import HigherReconstruction.HRFormsPackets
import HigherReconstruction.HRFormsMarked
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
open Grid.Sym

namespace Pieces
variable (T : Series P W)
def hit (z : Fin r → ZeroSeed k I W n) (i : Fin r) :=
  Weight.χ k (positions z i) •
    HRForms.atom (positions z) (bump (exteriors z) i)
      (eval T (base (List.ofFn z))) (replaceD (factors z) i)

omit [Fintype I] in
theorem one_inversion (z : Fin r → ZeroSeed k I W n) (i : Fin r)
    (π : Equiv.Perm (Fin r)) :
    inversions (positions z + bump (exteriors z) i) π = 0 := by
  have hv (j : Fin r) (h : j≠i) :
      (positions z + bump (exteriors z) i) j = 0 := by
    simp [positions,Seed.letter,exteriors,bump,h]
  unfold inversions
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [tick]
  split
  next h =>
    by_cases e : π a = i
    · rw [hv (π b) (by rw [← e]; exact ne_of_lt h.2),mul_zero]
    · rw [hv _ e,zero_mul]
  next _ => rfl

omit [Fintype I] in
theorem step_letter (a : ZeroSeed k I W n) : a.step.letter = a.letter := by
  apply Prod.ext
  · change 1-((a.a+1:ℕ):ℤ) = 0-(a.a:ℤ)
    omega
  · rfl

theorem hit_moved (hs : Swap T) (z : Fin (r+1) → ZeroSeed k I W n)
    (i : Fin (r+1)) (π : Equiv.Perm (Fin (r+1))) (hi : π 0 = i) :
    hit T z i = marked T (z (π 0)).step (List.ofFn fun j : Fin r => z (π j.succ)) := by
  have hd (j : Fin r) : π j.succ ≠ i := by
    rw [← hi]
    exact fun h => Fin.succ_ne_zero j (π.injective h)
  have hw := row_permutation T hs (positions z) (bump (exteriors z) i) π
    (fun j => (z j).v) (replaceD (factors z) i)
    (hom_replace (factors z) (exteriors z) i (fun j => (z j).ω.property))
  rw [one_inversion,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul] at hw
  have hy : base (List.ofFn z) = List.ofFn fun j => (positions z j,(z j).v.val) := by
    rw [base,List.map_ofFn]; rfl
  rw [hit,hy,hw,HRForms.atom,← block_crossing,profile,
    List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.prod_cons,
    marked,step_letter,Seed.step_w,Seed.step,fe,base,prod,
    List.map_ofFn,List.map_ofFn,List.map_ofFn]
  subst i
  simp only [Function.comp_def,bump,replaceD,hd,if_true,if_false,add_zero]
  simp only [positions,exteriors,factors,Seed.letter,Nat.cast_succ,zero_sub,
    smul_mul_assoc,TensorProduct.tmul_smul,← mul_smul]
  rw [mul_comm]

theorem vertical_words (z : Fin r → ZeroSeed k I W n) :
    HRForms.vertical k n (Arrays P) (-(extD (List.ofFn z):ℤ))
      (value (List.ofFn z) T) = ∑ i, hit T z i := by
  have hd : -(extD (List.ofFn z):ℤ) = (∑ i, positions z i)+0 := by
    rw [← D_base,base,List.map_ofFn,D_fn,add_zero]; rfl
  have hv : value (List.ofFn z) T =
      HRForms.atom (positions z) (exteriors z) (eval T (base (List.ofFn z))) (factors z) := by
    rw [value_fn,base,List.map_ofFn]; rfl
  rw [hd,hv,atom_d (positions z) (exteriors z) 0 (eval T (base (List.ofFn z)))
    (factors z) (fun i => (z i).ω.property),positions_zero]
  simp only [show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul,HRForms.pre,Pi.zero_apply,
    ite_self,Finset.sum_const_zero,zero_add,hit]

#print axioms one_inversion
#print axioms hit_moved
#print axioms vertical_words

variable [CharZero k] {j b : ℕ}

def hitAt (z : Fin r → ZeroSeed k I W n) (m f : ℕ) (i : Fin r) : (hochOps P W).OL m n f :=
  if extD (List.ofFn z)+1 = f then view P W m n (-(f:ℤ)+1+1) (hit T z i) else 0

theorem vertical_projected (z : Fin r → ZeroSeed k I W n) (m f : ℕ) :
    (hochOps P W).verticalCut m n f (pack T m (List.ofFn z)) = ∑ i, hitAt T z m f i := by
  rw [pack_vert,vertical_words]
  by_cases h : extD (List.ofFn z)+1=f
  · simp only [if_pos h,map_sum,hitAt]
  · simp [h,hitAt]

theorem hitAt_moved (hs : Swap T) (z : Fin (r+1) → ZeroSeed k I W n)
    (m f : ℕ) (i : Fin (r+1)) (π : Equiv.Perm (Fin (r+1))) (hi : π 0 = i) :
    hitAt T z m f i =
      insertion T m f (z (π 0)).step (List.ofFn fun j : Fin r => z (π j.succ)) := by
  have he : extD (List.ofFn z) + 1 =
      (z (π 0)).step.a + extD (List.ofFn fun j : Fin r => z (π j.succ)) := by
    rw [extD_fn,extD_fn,← Equiv.sum_comp π (fun i => (z i).a),Fin.sum_univ_succ]
    change (z (π 0)).a + _ + 1 = (z (π 0)).a + 1 + _
    omega
  rw [hitAt,he,hit_moved T hs z i π hi,insertion]

theorem hit_sum (hs : Swap T) (u : Fin j → ZeroSeed k I W n) (m f : ℕ)
    (i : Fin (r+1)) :
    (∑ z : Fin (r+1) → Fin j, hitAt T (u ∘ z) m f i) =
      ∑ a : Fin j, ∑ z : Fin r → Fin j, insertion T m f (u a).step (List.ofFn (u ∘ z)) := by
  let π := Equiv.swap 0 i
  have hi : π 0 = i := Equiv.swap_apply_left 0 i
  rw [← WordSum.split_cons (r:=r) (J:=Fin j) (fun a z => insertion T m f (u a).step (List.ofFn (u ∘ z)))]
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Fin j))) _ _ fun z => ?_
  exact hitAt_moved T hs (u ∘ z) m f i π hi

theorem vertical_equation (hs : Swap T) (o : Weight.Labels I)
    (x : (polyOps k o W).Zero n) (u : Fin j → ZeroSeed k I W n)
    (hu : Matches o x m b u) (hf : f≤b) (r : ℕ) :
    (hochOps P W).verticalCut m n f (coeff o T x m r) =
      (r.choose 1:k) • derivative o T x m f (r-1) (unaryTerms x m) := by
  cases r with
  | zero => simp [coeff]
  | succ r =>
    rw [formal_vertical o T x u hu hf]
    simp only [vertical_projected]
    rw [Finset.sum_comm]
    simp only [hit_sum T hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.choose_one_right,Nat.cast_smul_eq_nsmul,Nat.add_sub_cancel,
      derivative_unary T o x u hu hf]

#print axioms hitAt_moved
#print axioms hit_sum
#print axioms vertical_equation
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
