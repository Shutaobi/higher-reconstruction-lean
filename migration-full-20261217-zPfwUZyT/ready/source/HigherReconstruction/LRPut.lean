import HigherReconstruction.LOProof
import HigherReconstruction.KWAtoms
import HigherReconstruction.LKObject
import HigherReconstruction.DiagonalSelectedTwRetractRows

/-! Before descent we use the *other* literal raw alphabet:
Native.Letter S = Σ (i,j), Σ n, IX i j n and unary +d.
Unlike the universal Grid, its actual basis already contains each
identity and the common LH projection is indexed by it. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj} {N : ℕ}
    (S : ShiftRows D E T)

theorem raw_head_atom (a : (Letter S)) (z : Words k (Letter S)) :
    taylor (raw S) (word [a] * z) = counit k (Letter S) z • (raw S) [a] +
      Rectifier.pair (raw S) (Finsupp.single a 1) (corestrict z) := by
  have eq : (taylor (raw S)).comp (LinearMap.mul k _ (word [a])) =
      (counit k (Letter S)).toLinearMap.smulRight ((raw S) [a]) +
      (Rectifier.pair (raw S) (Finsupp.single a 1)).comp corestrict := by
    apply HHBarMap.ext_word
    intro w
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.mul_apply',
      LinearMap.smulRight_apply,AlgHom.toLinearMap_apply,← word_append,
      taylor_word,corestrict_word,counit_word]
    match w with
    | [] => simp
    | [b] => simp [Rectifier.pair_single]
    | b::c::l => simp [raw]
  exact LinearMap.congr_fun eq z

theorem raw_head (a : Letters k (Letter S)) (z : Words k (Letter S)) :
    taylor (raw S) (letter a * z) = counit k (Letter S) z • unary (raw S) a +
      Rectifier.pair (raw S) a (corestrict z) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,add_mul,smul_add,hx,hy,LinearMap.add_apply]
    abel
  | single a r =>
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp]
    simp only [map_smul,smul_mul_assoc,letter_single,one_smul,raw_head_atom S,
      unary_single,LinearMap.smul_apply,smul_add]
    rw [smul_comm]

theorem matrix_curve (δ : Mat k (Letter S) N) (up : Upper δ) (i j : Fin N) :
    curved (raw S) δ i j =
      unary (raw S) (δ i j) + ∑ v, Rectifier.pair (raw S) (δ i v) (δ v j) := by
  rw [← image_eq δ (raw S) rfl,image,step δ up i j,map_add,map_sum]
  have e : taylor (raw S) (if i=j then (1 : Words k (Letter S)) else 0) = 0 := by
    split
    · rw [← word_nil,taylor_word]
    · exact map_zero _
  simp only [e,zero_add,raw_head S,empty_path δ up,FiniteTw.first δ up,Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro v _ hv
    simp [hv]


variable {δ ε : Mat k (Letter S) N}

theorem matrix_diff (d : Upper δ) (e : Upper ε) (x : Mat k (Letter S) N) (i j : Fin N) :
    SelectedCells.diff (raw S) δ ε x i j = unary (raw S) (x i j) +
      (∑ b, Rectifier.pair (raw S) (x i b) (ε b j)) +
      ∑ v, Rectifier.pair (raw S) (δ i v) (x v j) := by
  rw [← splice_taylor (raw S) rfl,splice_step d ε x i j,map_add,map_sum,map_sum]
  have au (a b : Fin N) : counit k (Letter S) (splice δ ε x a b) = 0 := sandwich_au _ _ _ _ _
  simp only [raw_head S,empty_path ε e,FiniteTw.first ε e,au,splice_read d e,
    zero_smul,zero_add,Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro v _ hv
    simp [hv]

theorem matrix_pair (e : Upper ε) (x y : Mat k (Letter S) N) (i j : Fin N) :
    SelectedCells.comp (raw S) 0 ε 0 x y i j = ∑ v, Rectifier.pair (raw S) (x i v) (y v j) := by
  rw [← twice_taylor (raw S) rfl,twice,sandwich_empty,map_sum]
  have au (a b : Fin N) : counit k (Letter S) (splice ε 0 y a b) = 0 :=
    sandwich_au _ _ _ _ _
  simp only [raw_head S,au,zero_smul,zero_add,splice_read e upper_zero]

theorem matrix_zero (x : Mat k (Letter S) N) (i j : Fin N) :
    SelectedCells.diff (raw S) 0 0 x i j = unary (raw S) (x i j) := by
  rw [matrix_diff S upper_zero upper_zero]
  simp


#print axioms matrix_curve
#print axioms matrix_diff
#print axioms matrix_pair
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj} {N : ℕ}
    (S : ShiftRows D E T)

variable {L : Layout Slot.{0} N} {a b : Fin 4} {o : Slot.{0}}

theorem linear_typed (i j : Slot.{0}) (n : ℤ) (x : (Ch S i j).X n) :
    ∀ z ∈ (linear S i j n x).support,
      ((inc S).source z = i ∧ (inc S).target z = j) ∧ g S z = n-1 := by
  rw [linear_apply]
  exact encode_typed S i j n x

theorem linear_d (i j : Slot.{0}) (n : ℤ) (x : (Ch S i j).X n) :
    unary (raw S) (linear S i j n x) =
      linear S i j (n+1) ((Ch S i j).d n x) := by
  rw [linear_apply,differential,linear_apply]

def negRow (i j : Slot.{0}) (x : (Ch S i j).X 0) : Letters k (Letter S) :=
  linear S i j 0 (-x)

theorem linear_dminus (i j : Slot.{0}) (x : (Ch S i j).X 0) :
    unary (raw S) (negRow S i j x) =
      -linear S i j (0+1) ((Ch S i j).d 0 x) := by
  rw [negRow,linear_d,map_neg,map_neg]

theorem linear_top (i j l : Slot.{0}) (n : ℤ) (x : (Ch S i j).X 1)
    (y : (Ch S j l).X n) :
    Rectifier.pair (raw S) (linear S i j 1 x) (linear S j l n y) =
      linear S i l (1+n) (D.dg.m rfl x y) := by
  rw [linear_apply,linear_apply,linear_apply,product,sub_self,
    show koszulSign k 0 = 1 by simp [koszulSign],one_smul]

theorem linear_minus (i j l : Slot.{0}) (n : ℤ) (x : (Ch S i j).X 0)
    (y : (Ch S j l).X n) :
    Rectifier.pair (raw S) (negRow S i j x) (linear S j l n y) =
      linear S i l (0+n) (D.dg.m rfl x y) := by
  rw [negRow,linear_apply,linear_apply,product,← linear_apply,
    show koszulSign k (0-1) = -1 by unfold koszulSign;rw [if_neg (by decide)],
    neg_one_smul,map_neg,LinearMap.neg_apply,map_neg,neg_neg]

/-- Original finite twisted range in D; q is genuinely sparse and
upper triangular. The two maps and the inverse homotopy are raw
morphisms of the original enhancement, in the signed suffix convention. -/
structure RawTw (S : ShiftRows D E T) (L : Layout Slot.{0} N) (o : Slot.{0}) (a b : Fin 4) where
  r : Fin N
  singleton : L.active a = {r}
  object : L.atSlot a r = o
  q : ∀ i j, (Ch S (L.atSlot b i) (L.atSlot b j)).X 1
  upper : ∀ i j, j ≤ i → q i j = 0
  sparse : ∀ i j, (i ∉ L.active b ∨ j ∉ L.active b) → q i j = 0
  flat : ∀ i j, (Ch S (L.atSlot b i) (L.atSlot b j)).d 1 (q i j) +
    (∑ s, D.dg.m (show (1:ℤ)+1=1+1 from rfl) (q i s) (q s j)) = 0
  ret : Table.Suffix.Witness D.dg (S.labels.obj ∘ L.atSlot b) q (L.active b) (S.labels.obj o)

namespace RawTw
variable {S} (R : RawTw S L o a b)
local notation "objs" => L.atSlot b

def delta : Mat k (Letter S) N :=
  fun i j => linear S (objs i) (objs j) 1 (R.q i j)

def x : Mat k (Letter S) N :=
  fun i j => if R.r=i then negRow S o (objs j) (R.ret.ep j) else 0

def y : Mat k (Letter S) N :=
  fun i j => if R.r=j then linear S (objs i) o 0 (R.ret.ex i) else 0

def hom : Mat k (Letter S) N :=
  fun i j => if R.r=i then if R.r=j then linear S o o (-1) R.ret.h else 0 else 0

def ident : Mat k (Letter S) N := ActiveRows.atom R.r R.r (one S o)

theorem strict : Upper R.delta := by
  intro i j e
  rw [delta,R.upper i j e,map_zero]

theorem mc : curved (raw S) R.delta = 0 := by
  funext i j
  have e := congrArg (linear S (objs i) (objs j) (1+1)) (R.flat i j)
  rw [map_add,map_sum,map_zero] at e
  simp only [matrix_curve S R.delta R.strict,delta,linear_d,linear_top]
  exact e

theorem proj (i : Fin N) :
    (Ch S o (objs i)).d 0 (R.ret.ep i) =
      ∑ j, D.dg.m (zero_add 1) (R.ret.ep j) (R.q j i) := by
  by_cases hi : i ∈ L.active b
  · exact R.ret.dp i hi
  · simp [R.ret.outP i hi,fun j => R.sparse j i (.inr hi)]

theorem incl (i : Fin N) :
    (Ch S (objs i) o).d 0 (R.ret.ex i) +
      (∑ j, D.dg.m (show (1:ℤ)+0=0+1 by decide) (R.q i j) (R.ret.ex j)) = 0 := by
  by_cases hi : i ∈ L.active b
  · exact R.ret.dx i hi
  · simp [R.ret.outX i hi,fun j => R.sparse i j (.inl hi)]

theorem dx : SelectedCells.diff (raw S) 0 R.delta R.x = 0 := by
  funext i j
  rw [matrix_diff S upper_zero R.strict]
  by_cases e : R.r=i
  · subst i
    have u := congrArg (linear S o (objs j) (0+1)) (R.proj j)
    rw [map_sum] at u
    simp only [x,delta,if_true,linear_dminus,linear_minus,Pi.zero_apply,map_zero,
      LinearMap.zero_apply,Finset.sum_const_zero,add_zero]
    rw [u]
    exact neg_add_cancel _
  · simp [x,e]

theorem dy : SelectedCells.diff (raw S) R.delta 0 R.y = 0 := by
  funext i j
  rw [matrix_diff S R.strict upper_zero]
  by_cases e : R.r=j
  · subst j
    have u := congrArg (linear S (objs i) o (0+1)) (R.incl i)
    rw [map_add,map_sum,map_zero] at u
    simp only [y,delta,if_true,linear_d,linear_top,Pi.zero_apply,map_zero,
      Finset.sum_const_zero,add_zero]
    exact u
  · simp [y,e]

theorem back : SelectedCells.diff (raw S) 0 0 R.hom =
    SelectedCells.comp (raw S) 0 R.delta 0 R.x R.y - R.ident := by
  funext i j
  rw [matrix_zero S,Pi.sub_apply,Pi.sub_apply,matrix_pair S R.strict]
  by_cases e : R.r=i
  · subst i
    by_cases f : R.r=j
    · subst j
      have u := congrArg (linear S o o 0) R.ret.dh
      rw [map_sub,map_sum,linear_apply S o o 0 (D.dg.id _),one_at] at u
      simp only [x,y,hom,ident,ActiveRows.atom,if_true,linear_d,linear_minus]
      exact u
    · simp [y,hom,ident,ActiveRows.atom,f]
  · simp [x,hom,ident,ActiveRows.atom,e]

#print axioms mc
#print axioms dx
#print axioms dy
#print axioms back
end RawTw
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj} {N : ℕ}
    (S : ShiftRows D E T)

namespace RawTw
variable {S} {L : Layout Slot.{0} N} {a b : Fin 4} {o : Slot.{0}} (R : RawTw S L o a b)

theorem tagged {i j : Fin 4} {n : ℤ} (p : Mat k (Letter S) N)
    (ok : ∀ r s z, z ∈ (p r s).support →
       r ∈ L.active i ∧ s ∈ L.active j ∧
       ((inc S).source z = L.atSlot i r ∧ (inc S).target z = L.atSlot j s) ∧ g S z = n) :
    At L (inc S) (g S) i j n p := by
  constructor
  · intro r s z hz
    obtain ⟨h,h',q,_⟩ := ok _ _ _ hz
    exact ⟨h,h',q⟩
  · intro r s z hz
    simpa only [add_zero,sub_zero] using (ok _ _ _ hz).2.2.2

theorem delta_at : At L (inc S) (g S) b b 0 R.delta := by
  apply tagged
  intro i j z hz
  rw [delta] at hz
  by_cases u : i ∈ L.active b ∧ j ∈ L.active b
  · exact ⟨u.1,u.2,linear_typed S _ _ _ _ z hz⟩
  · rw [R.sparse i j (not_and_or.mp u),map_zero] at hz
    simp at hz

theorem x_at : At L (inc S) (g S) a b (-1) R.x := by
  apply tagged
  intro i j z hz
  by_cases e : R.r=i
  · subst i
    rw [x,if_pos rfl,negRow] at hz
    have hj : j ∈ L.active b := by
      by_contra u
      simp [R.ret.outP j u] at hz
    rw [R.object]
    exact ⟨by simp [R.singleton],hj,linear_typed S _ _ _ _ z hz⟩
  · simp [x,e] at hz

theorem y_at : At L (inc S) (g S) b a (-1) R.y := by
  apply tagged
  intro i j z hz
  by_cases e : R.r=j
  · subst j
    rw [y,if_pos rfl] at hz
    have hi : i ∈ L.active b := by
      by_contra u
      simp [R.ret.outX i u] at hz
    rw [R.object]
    exact ⟨hi,by simp [R.singleton],linear_typed S _ _ _ _ z hz⟩
  · simp [y,e] at hz

theorem hom_at : At L (inc S) (g S) a a (-2) R.hom := by
  apply tagged
  intro i j z hz
  by_cases e : R.r=i
  · subst i
    by_cases f : R.r=j
    · subst j
      rw [hom,if_pos rfl,if_pos rfl] at hz
      rw [R.object]
      exact ⟨by simp [R.singleton],by simp [R.singleton],linear_typed S _ _ _ _ z hz⟩
    · simp [hom,f] at hz
  · simp [hom,e] at hz

theorem ident_at : At L (inc S) (g S) a a (-1) R.ident := by
  apply tagged
  intro i j z hz
  by_cases e : R.r=i
  · subst i
    by_cases f : R.r=j
    · subst j
      rw [ident,ActiveRows.atom,if_pos rfl,if_pos rfl,← one_at S o] at hz
      rw [R.object]
      exact ⟨by simp [R.singleton],by simp [R.singleton],encode_typed S _ _ _ _ z hz⟩
    · simp [ident,ActiveRows.atom,f] at hz
  · simp [ident,ActiveRows.atom,e] at hz

#print axioms delta_at
#print axioms x_at
#print axioms y_at
#print axioms hom_at
#print axioms ident_at
end RawTw
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
