import HigherReconstruction.PaperJoins.Sec033ActualEtaFreeSchoutenSubalgebraOrdinaryAxis
import HigherReconstruction.PaperJoins.Sec033ActualRelativeBraceBracketHHDifferential
import HigherReconstruction.OddRoofDRWindows
import HigherReconstruction.OddRoofPolyComplete

/-! Remark 3.3: the actual restricted filtered complexes are complete,
not just subspaces of a complete ambient space. The source uses its
actual eta-free projection. Target stabilization uses the original
length-indexed cutoff, unchanged by central shifts. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.DiagonalTower
variable {k I : Type} [Field k] [DecidableEq I]
set_option maxHeartbeats 900000

def etaFreeSpace33 : Submodule k (Poly k I) where
  carrier := {x | EtaFree33 x}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy s hs
    change x s+y s=0
    rw [hx s hs,hy s hs,add_zero]
  smul_mem' := by
    intro c x hx s hs
    change c • x s=0
    rw [hx s hs,smul_zero]

def relativeSourceTail33 (W : ℕ) (p r : ℤ) : Submodule k (Poly k I) :=
  space k I W p r ⊓ etaFreeSpace33

theorem relativeSourceTail_mono33 {W : ℕ} {p r s : ℤ} (h : r≤s) :
    relativeSourceTail33 (k:=k) (I:=I) W p s ≤ relativeSourceTail33 W p r :=
  fun _ hx => ⟨space_mono h hx.1,hx.2⟩

variable [Fintype I]

theorem relativeSourceTail_br33 (z : Labels I) {W : ℕ} {p q r s : ℤ} {x y : Poly k I}
    (hx : x∈relativeSourceTail33 W p r) (hy : y∈relativeSourceTail33 W q s) :
    br z p q x y ∈ relativeSourceTail33 W (p+q) (r+s) :=
  ⟨bracket_space z hx.1 hy.1,etaFree_br33 z p q hx.2 hy.2⟩

omit [Fintype I] in
/-- Every compatible system of actual relative positive source
representatives has a limit in the SAME restricted complete source. -/
theorem relativeSource_realize33 {W : ℕ} {p : ℤ}
    (x : ℕ → relativeSourceTail33 (k:=k) (I:=I) W p 1)
    (h : ∀ m n : ℕ, m≤n → (x n).val-(x m).val ∈ relativeSourceTail33 W p ((m:ℤ)+1)) :
    ∃ v : relativeSourceTail33 (k:=k) (I:=I) W p 1,
      ∀ n : ℕ, v.val-(x n).val∈relativeSourceTail33 W p ((n:ℤ)+1) := by
  let y : ℕ → Pos k I W p := fun n=>⟨(x n).val,(x n).property.1⟩
  obtain ⟨v,hv⟩ := realize_representatives y (fun m n hmn=>(h m n hmn).1)
  let z := etaFreeProjection33 v.val
  have hz : z∈relativeSourceTail33 W p 1 :=
    ⟨etaFreeProjection_space33 v.property,etaFreeProjection_etaFree33 v.val⟩
  refine ⟨⟨z,hz⟩,fun n=>⟨?_,?_⟩⟩
  · have h' : v.val-(x n).val∈space k I W p ((n:ℤ)+1) := hv n
    have H := etaFreeProjection_space33 h'
    rw [map_sub,etaFreeProjection_id33 (x n).property.2] at H
    exact H
  · exact (etaFreeSpace33 (k:=k) (I:=I)).sub_mem hz.2 (x n).property.2

omit [Fintype I] in
def relativeSourceComplex33 (W : ℕ) (r : ℤ) : Cochain k where
  X n := relativeSourceTail33 (k:=k) (I:=I) W (n+1) r
  d _ := 0
  dd _ _ := rfl

#print axioms relativeSourceTail_br33
#print axioms relativeSource_realize33
end HigherReconstruction.OddRoof.DiscChart.Weight

namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.DiagonalTower
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)
set_option maxHeartbeats 1050000

def relativeTargetTail33 (j : Side) (M r p : ℤ) : Submodule k (Arrays P) :=
  tail P j M r p ⊓ periodBalancedSpace33 (Characteristic.Unfold.factor j.parity)

omit [CharZero k] in
theorem relativeTargetTail_mono33 {j : Side} {M r s p : ℤ} (h : r≤s) :
    relativeTargetTail33 P j M s p ≤ relativeTargetTail33 P j M r p :=
  fun _ hx=>⟨tail_mono P h hx.1,hx.2⟩

theorem relativeTargetTail_d33 {j : Side} {M r p : ℤ} {x : Arrays P}
    (hx : x∈relativeTargetTail33 P j M r p) :
    dAt P j p x∈relativeTargetTail33 P j M r (p+1) := by
  refine ⟨tail_d P hx.1,?_⟩
  cases j
  · exact periodBalanced_evenD33 P hx.2
  · exact periodBalanced_oddD33 P hx.2
  · exact periodBalanced_oddD33 P hx.2

omit [CharZero k] in
theorem relativeTargetTail_br33 {j : Side} {M r s p q : ℤ} {x y : Arrays P}
    (hx : x∈relativeTargetTail33 P j M r p) (hy : y∈relativeTargetTail33 P j M s q) :
    br P j p q x y ∈ relativeTargetTail33 P j M (r+s) (p+q) := by
  refine ⟨tail_bracket P hx.1 hy.1,?_⟩
  exact periodBalanced_bracket33 j.parity P.g (Characteristic.Unfold.factor j.parity) p q
    (by cases j <;> decide) hx.2 hy.2

def relativeTargetComplex33 (j : Side) (M r : ℤ) : Cochain k where
  X n := relativeTargetTail33 P j M r (n+1)
  d n := (dAt P j (n+1)).restrict (fun _ => relativeTargetTail_d33 P)
  dd _ x := Subtype.ext (tail_square P x.property.1)

/-- Every actual compatible system of positive relative target
representatives stabilizes at the original length cutoff. Both words
in a balancing relation have the SAME length, hence use the SAME
representative. This proves relative completeness genuinely. -/
theorem relativeTarget_realize33 {j : Side} {M p : ℤ}
    (x : ℕ → relativeTargetTail33 P j M 1 p)
    (h : ∀ m n : ℕ, m≤n → (x n).val-(x m).val∈relativeTargetTail33 P j M ((m:ℤ)+1) p) :
    ∃ v : relativeTargetTail33 P j M 1 p,
      ∀ n : ℕ, v.val-(x n).val∈relativeTargetTail33 P j M ((n:ℤ)+1) p := by
  let f : Arrays P := fun w => (x (cutoff I M p w.length)).val w
  have hf : f∈Pos P j M p := local_tail P fun _ => ⟨_,(x _).property.1,rfl⟩
  have fb : PeriodBalanced33 (Characteristic.Unfold.factor j.parity) f := by
    intro l r b i n a m
    dsimp [f]
    simp only [List.length_append,List.length_cons]
    exact (x (cutoff I M p (l.length+(r.length+1)))).property.2 l r b i n a m
  refine ⟨⟨f,hf,fb⟩,fun n=>⟨?_,(periodBalancedSpace33 (k:=k) (T:=P.S) (Characteristic.Unfold.factor j.parity)).sub_mem fb (x n).property.2⟩⟩
  change f-(x n).val∈tail P j M ((n:ℤ)+1) p
  apply local_tail P
  intro w
  let a := cutoff I M p w.length
  let b := max a n
  have h₁ : (x b).val-(x a).val∈tail P j M ((a:ℤ)+1) p := (h a b (le_max_left _ _)).1
  have h₂ : (x b).val-(x n).val∈tail P j M ((n:ℤ)+1) p := (h n b (le_max_right _ _)).1
  have e : (x b).val w=(x a).val w := sub_eq_zero.mp (word_vanish P h₁ w le_rfl)
  refine ⟨_,h₂,?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,e]

#print axioms relativeTargetTail_d33
#print axioms relativeTargetTail_br33
#print axioms relativeTargetComplex33
#print axioms relativeTarget_realize33
end HigherReconstruction.OddRoof.Taylor.Prism
