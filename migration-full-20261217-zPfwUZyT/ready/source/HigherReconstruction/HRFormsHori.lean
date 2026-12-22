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
namespace Pieces
variable [CharZero k] (o : Weight.Labels I) (T : Series P W)

def preAt (m f : ℕ) (u v : List (ZeroSeed k I W n)) : (hochOps P W).OL m n f :=
  if extD u + extD v = f then view P W m n (-(f:ℤ)+1+1) (inc T o u v) else 0

theorem preAt_nonpair (m f : ℕ) (u v : List (ZeroSeed k I W n)) (h : u.length≠2) :
    preAt o T m f u v = 0 := by
  rcases u with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · simp [preAt,inc,base,Shift.pre]
  · simp [preAt,inc,base,Shift.pre]
  · simp at h
  · simp [preAt,inc,base,Shift.pre]

omit [CharZero k] in
theorem join_letter (a c : ZeroSeed k I W n) :
    (a.join c o).letter = Shift.binary o a.letter c.letter := by
  apply Prod.ext
  · change 1-((a.a+c.a:ℕ):ℤ) = (0-(a.a:ℤ)) + (0-(c.a:ℤ)) + 1
    omega
  · rfl

theorem preAt_pair (m f : ℕ) (a c : ZeroSeed k I W n) (v : List (ZeroSeed k I W n)) :
    preAt o T m f [a,c] v = insertion T m f (a.join c o) v := by
  have ed : extD [a,c] = a.a+c.a := by simp [extD]
  have ev : (a.join c o).a = a.a+c.a := rfl
  rw [preAt,insertion,ed,ev]
  split
  next _ =>
    apply congrArg
    rw [inc,marked,join_letter,Seed.join_w,ev]
    simp only [fe,base,prod,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Shift.pre,incomingCross,Shift.binary,Seed.letter,Nat.cast_add,zero_sub,smul_mul_assoc,
      TensorProduct.tmul_smul,← mul_smul,← Weight.sign_sum]
    congr 2
    ring
  next _ => rfl

variable {j b : ℕ}
theorem collapse_pair (m f : ℕ) (u : Fin j → ZeroSeed k I W n) (l : ℕ) :
    (∑ a : Fin 2 → Fin j, ∑ v : Fin l → Fin j,
      preAt o T m f (List.ofFn (u ∘ a)) (List.ofFn (u ∘ v))) =
      ∑ i, ∑ h, ∑ v : Fin l → Fin j,
        insertion T m f ((u i).join (u h) o) (List.ofFn (u ∘ v)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => Fin j)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => Fin j)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_unique]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [List.ofFn_succ,Fin.consEquiv,preAt_pair]

theorem incoming_split (m f : ℕ) (u : Fin j → ZeroSeed k I W n)
    (s : Finset (Fin r)) :
    (∑ z : Fin r → Fin j, preAt o T m f (splitAt (u ∘ z) s) (splitAt (u ∘ z) sᶜ)) =
    if s.card=2 then ∑ i, ∑ h, ∑ v : Fin (r-2) → Fin j,
      insertion T m f ((u i).join (u h) o) (List.ofFn (u ∘ v)) else 0 := by
  have hv := WordSum.split_sum (fun a c : List (Fin j) =>
    preAt o T m f (a.map u) (c.map u)) s
  simp only [List.map_ofFn,List.map_map] at hv
  refine hv.trans ?_
  by_cases h : s.card=2
  · rw [if_pos h,h]
    exact collapse_pair o T m f u _
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      preAt_nonpair o T m f _ _ (by simpa using h)

theorem words_projected (hc : Core T o) (z : Fin r → ZeroSeed k I W n) (m f : ℕ) :
    (hochOps P W).horizontalCut m n f (pack T m (List.ofFn z)) +
      (2:k)⁻¹ • (∑ s : Finset (Fin r), (hochOps P W).quadraticCut m n f
        (pack T m (splitAt z s)) (pack T m (splitAt z sᶜ))) =
      ∑ s : Finset (Fin r), preAt o T m f (splitAt z s) (splitAt z sᶜ) := by
  simp only [pack_hor,pack_pair,preAt,ext_pair]
  by_cases h : extD (List.ofFn z)=f
  · simp only [if_pos h]
    have e := congrArg (view P W m n (-(f:ℤ)+1+1)) (words_identity z T o hc)
    simp only [map_add,map_smul,map_sum] at e
    exact e
  · simp [h]

theorem horizontal_equation (hc : Core T o) (x : (polyOps k o W).Zero n)
    (u : Fin j → ZeroSeed k I W n) (hu : Matches o x m b u) (hf : f ≤ b) (r : ℕ) :
    (hochOps P W).horizontalCut m n f (coeff o T x m r) +
      (2:k)⁻¹ • (∑ s : Finset (Fin r), (hochOps P W).quadraticCut m n f
       (coeff o T x m s.card) (coeff o T x m (r-s.card))) =
      (r.choose 2:k) • derivative o T x m f (r-2) (bracketTerms x m) := by
  rw [formal_horizontal o T x u hu hf]
  simp only [formal_split o T x u hu hf]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Finset (Fin r))),Finset.smul_sum,
    ← Finset.sum_add_distrib]
  simp only [words_projected o T hc]
  rw [Finset.sum_comm]
  simp only [incoming_split]
  rw [WordSum.pair_count, Nat.cast_smul_eq_nsmul, derivative_binary T o x u hu hf]

#print axioms preAt_pair
#print axioms incoming_split
#print axioms words_projected
#print axioms horizontal_equation
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
