import HigherReconstruction.PaperJoins.Sec033ActualRelativeTaggedWordCutLinearity
import HigherReconstruction.OddRoofTailQuasi
import HigherReconstruction.HHBarCharTaylor

/-! Remark3.3 even actual cochain projection onto period-balanced arrays.
On the actual exterior basis we read the zero Laurent word and extend
period-multilinearly. The source and target remain actual full arrays. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
variable {k T : Type*} [Field k]
set_option maxHeartbeats 950000

def periodGround33 (w : List (T × ℤ)) : List (T × ℤ) :=
  plain (w.map Prod.fst)

def periodPower33 (w : List (T × ℤ)) : ℤ := (w.map Prod.snd).sum

private theorem ground_first33 (w : List (T × ℤ)) :
    (periodGround33 w).map Prod.fst = w.map Prod.fst := plain_fst _

@[simp] theorem ground_append33 (l r : List (T × ℤ)) :
    periodGround33 (l++r) = periodGround33 l ++ periodGround33 r := by
  simp [periodGround33,plain]

@[simp] theorem power_append33 (l r : List (T × ℤ)) :
    periodPower33 (l++r) = periodPower33 l + periodPower33 r := by
  simp [periodPower33]

@[simp] theorem power_cons33 (a : T × ℤ) (w : List (T × ℤ)) :
    periodPower33 (a::w) = a.2 + periodPower33 w := rfl

def evenRelativeProjection33 : Module.End k (Co k (T × ℤ)) where
  toFun f w := Characteristic.Unfold.shift (periodPower33 w) (f (periodGround33 w))
  map_add' f h := by
    funext w
    exact map_add _ _ _
  map_smul' c f := by
    funext w
    exact map_smul (Characteristic.Unfold.shift (periodPower33 w) :
      Letters k (T × ℤ) →ₗ[k] Letters k (T × ℤ)) c (f (periodGround33 w))

@[simp] theorem evenRelativeProjection_eval33 (f : Co k (T × ℤ)) (w : List (T × ℤ)) :
    evenRelativeProjection33 f w =
      Characteristic.Unfold.shift (periodPower33 w) (f (periodGround33 w)) := rfl

theorem evenRelativeProjection_balanced33 (f : Co k (T × ℤ)) :
    PeriodBalanced33 1 (evenRelativeProjection33 f) := by
  apply periodBalanced_of_slot33
  intro l r b e n
  rw [evenRelativeProjection_eval33,evenRelativeProjection_eval33,shift_join]
  simp only [one_mul,ground_append33,power_append33,power_cons33]
  have e' : periodPower33 l + (e+n+periodPower33 r) =
      periodPower33 l + (e+periodPower33 r)+n := by omega
  rw [e']
  rfl

theorem evenRelativeProjection_id33 {f : Co k (T × ℤ)} (hf : PeriodBalanced33 1 f) :
    evenRelativeProjection33 f = f := by
  funext w
  let W : List (PeriodTag33 T) := w.map fun a => ((a.1,0),a.2)
  have ha : W.map (periodApplyTag33 1) = w := by
    simp only [W,List.map_map,Function.comp_def,periodApplyTag33,one_mul,zero_add]
    induction w with
    | nil => rfl
    | cons a w ih => cases a; simp only [List.map_cons,ih]
  have hb : W.map Prod.fst = periodGround33 w := by
    simp only [W,periodGround33,plain,List.map_map,Function.comp_def]
  have hc : periodTagTotal33 W = periodPower33 w := by
    simp only [W,periodTagTotal33,periodPower33,List.map_map,Function.comp_def]
  have h := periodBalanced_tagged33 hf W
  rw [one_mul,ha,hb,hc] at h
  exact h.symm

theorem evenRelativeProjection_square33 (f : Co k (T × ℤ)) :
    evenRelativeProjection33 (evenRelativeProjection33 f) = evenRelativeProjection33 f :=
  evenRelativeProjection_id33 (evenRelativeProjection_balanced33 f)

theorem evenRelativeProjection_plain33 (f : Co k (T × ℤ)) (w : List T) :
    evenRelativeProjection33 f (plain w) = f (plain w) := by
  have h : periodPower33 (plain w) = 0 := by
    induction w with
    | nil => rfl
    | cons a w ih => change 0+periodPower33 (plain w)=0; rw [ih,zero_add]
  rw [evenRelativeProjection_eval33,h,shift_zero,periodGround33,plain_fst]

theorem evenRelativeProjection_normal33 {u : T} {f : Co k (T × ℤ)}
    (hf : norm (u,0) f) : norm (u,0) (evenRelativeProjection33 f) := by
  intro w hw
  have hg : (u,0) ∈ periodGround33 w := by
    unfold periodGround33 plain
    apply List.mem_map.mpr
    exact ⟨u,List.mem_map.mpr ⟨(u,0),hw,rfl⟩,rfl⟩
  rw [evenRelativeProjection_eval33,hf _ hg,map_zero]

theorem evenRelativeProjection_grade33 {g : T → ℤ} {p : ℤ} {f : Co k (T × ℤ)}
    (hf : HigherReconstruction.Characteristic.ArrayGraded (wt false g) p f) :
    HigherReconstruction.Characteristic.ArrayGraded (wt false g) p (evenRelativeProjection33 f) := by
  intro w a ha
  let m := periodPower33 w
  let a₀ : T × ℤ := (a.1,a.2-m)
  have ea : (a₀.1,a₀.2+m)=a := by
    rcases a with ⟨b,e⟩
    exact Prod.ext rfl (by dsimp [a₀]; omega)
  rw [Finsupp.mem_support_iff,evenRelativeProjection_eval33,← ea,shift_coeff33] at ha
  have h := hf _ _ (Finsupp.mem_support_iff.mpr ha)
  rw [periodGround33,degree_plain] at h
  rw [degree_wt]
  change g a.1 + 2*a.2 = origin g w + charge false w + p
  change g a.1 + 2*(a.2-m) = origin g w + p at h
  have hm : charge false w = 2*m := rfl
  omega

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Palette k I)

private theorem actual_relative_projection_changes33 (w : List (P.S × ℤ)) (a : P.S × ℤ) :
    changeInt P false (periodGround33 w) (a.1,a.2-periodPower33 w) =
      changeInt P false w a ∧
    changeExt P (periodGround33 w) (a.1,a.2-periodPower33 w) = changeExt P w a := by
  have he : degree (exterior P) (periodGround33 w) = degree (exterior P) w := by
    simp only [degree,exterior,periodGround33,plain,List.map_map,Function.comp_def]
    rfl
  let h : P.S → ℤ := fun a => P.g a + 1
  have hi : internal P false = wt false h := by
    funext a
    simp only [internal,wt,h]
    ring
  have hg : degree (wt false h) (periodGround33 w) = origin h w := by
    rw [periodGround33,degree_plain,origin]
  rw [changeInt,changeInt,hi,hg,degree_wt,changeExt,changeExt,he]
  constructor
  · simp only [wt,step,charge,periodPower33]
    ring
  · rfl

theorem evenRelativeProjection_filtered33 {M s : ℤ} {f : Co k (P.S × ℤ)}
    (hf : Filtered P M s false f) : Filtered P M s false (evenRelativeProjection33 f) := by
  intro w a ha
  let a₀ : P.S × ℤ := (a.1,a.2-periodPower33 w)
  have ea : (a₀.1,a₀.2+periodPower33 w)=a := by
    rcases a with ⟨b,e⟩
    exact Prod.ext rfl (by dsimp [a₀]; omega)
  rw [Finsupp.mem_support_iff,evenRelativeProjection_eval33,← ea,shift_coeff33] at ha
  have h := hf _ _ (Finsupp.mem_support_iff.mpr ha)
  change s ≤ weight P M false (periodGround33 w) a₀ at h
  rcases actual_relative_projection_changes33 P w a with ⟨h₁,h₂⟩
  simpa only [weight,a₀,h₁,h₂] using h

theorem evenRelativeProjection_tail33 {M s p : ℤ} {f : Co k (P.S × ℤ)}
    (hf : f ∈ Prism.tail P .even M s p) :
    evenRelativeProjection33 f ∈ Prism.tail P .even M s p := by
  rw [Prism.tail_iff] at hf ⊢
  exact ⟨⟨evenRelativeProjection_normal33 hf.1.1, evenRelativeProjection_grade33 (k:=k) (g:=P.g) (p:=p) (f:=f) hf.1.2⟩,
    evenRelativeProjection_filtered33 P hf.2⟩

#print axioms evenRelativeProjection_balanced33
#print axioms evenRelativeProjection_id33
#print axioms evenRelativeProjection_tail33
end HigherReconstruction.OddRoof.Taylor
