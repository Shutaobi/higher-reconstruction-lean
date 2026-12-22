import HigherReconstruction.DiagonalSelectedBarArrow
import HigherReconstruction.HHBarElevQuasi
import HigherReconstruction.HHBarQuotient
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation Characteristic.Unfold HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {B : Type z}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

abbrev LRows (k : Type u) [Field k] (A : Type w) (B : Type z) :=
  A → Letters k B
abbrev lin (x : LRows k A B) := Finsupp.linearCombination k x

def linearRows (f : k →+* h) (x : LRows k A B) : LRows h A B :=
  fun i => rowChange f B (x i)

theorem lin_apply (f : k →+* h) (a : LRows k A B) (x : Letters k A) :
    rowChange f B (lin a x) = lin (linearRows f a) (rowChange f A x) := by
  apply comb_change f (rowChange f B)
  · intro t z
    ext i
    exact map_mul f _ _
  · intro i
    simp [lin,linearRows]

structure LinearInverse (k : Type u) [Field k] (A : Type w) (B : Type z) where
  back : LRows k B A
  homA : LRows k A A
  homB : LRows k B B

def LinearInverse.change (T : LinearInverse k A B) (f : k →+* h) : LinearInverse h A B :=
  ⟨linearRows f T.back,linearRows f T.homA,linearRows f T.homB⟩

def Graded (g : A → ℤ) (g' : B → ℤ) (p : ℤ) (a : LRows k A B) : Prop :=
  ∀ i j, j ∈ (a i).support → g' j = g i+p

theorem graded_iff (f : k →+* h) (g : A → ℤ) (g' : B → ℤ) (p : ℤ) (a : LRows k A B) :
    Graded g g' p (linearRows f a) ↔ Graded g g' p a := by simp only [Graded,linearRows,row_support]

structure LinearInverse.Valid (T : LinearInverse k A B) (g : A → ℤ) (g' : B → ℤ)
    (da : LRows k A A) (db : LRows k B B) (r : LRows k A B) : Prop where
  back_grade : Graded g' g 0 T.back
  homA_grade : Graded g g (-1) T.homA
  homB_grade : Graded g' g' (-1) T.homB
  back_chain : ∀ i, lin da (T.back i) = lin T.back (db i)
  back_source : ∀ i, lin T.back (r i) - Finsupp.single i 1 =
    lin da (T.homA i) + lin T.homA (da i)
  back_target : ∀ i, lin r (T.back i) - Finsupp.single i 1 =
    lin db (T.homB i) + lin T.homB (db i)

theorem LinearInverse.change_iff (T : LinearInverse k A B) (f : k →+* h)
    (g : A → ℤ) (g' : B → ℤ) (da : LRows k A A) (db : LRows k B B) (r : LRows k A B) :
    (T.change f).Valid g g' (linearRows f da) (linearRows f db) (linearRows f r) ↔ T.Valid g g' da db r := by
  constructor
  · intro s
    refine ⟨(graded_iff f ..).mp s.back_grade,(graded_iff f ..).mp s.homA_grade,
      (graded_iff f ..).mp s.homB_grade,fun i => row_inj f ?_,fun i => row_inj f ?_,fun i => row_inj f ?_⟩
    · simp only [lin_apply]; exact s.back_chain i
    · simp only [map_sub,map_add,lin_apply,row_single,map_one]; exact s.back_source i
    · simp only [map_sub,map_add,lin_apply,row_single,map_one]; exact s.back_target i
  · intro s
    refine ⟨(graded_iff f ..).mpr s.back_grade,(graded_iff f ..).mpr s.homA_grade,
      (graded_iff f ..).mpr s.homB_grade,?_,?_,?_⟩
    · intro i
      exact (lin_apply f da _).symm.trans ((congrArg (rowChange f A) (s.back_chain i)).trans (lin_apply f T.back _))
    · intro i
      simpa only [map_sub,map_add,lin_apply,row_single,map_one] using congrArg (rowChange f A) (s.back_source i)
    · intro i
      simpa only [map_sub,map_add,lin_apply,row_single,map_one] using congrArg (rowChange f B) (s.back_target i)

theorem lin_fiber {g : A → ℤ} {g' : B → ℤ} {p n : ℤ} {a : LRows k A B}
    (ha : Graded g g' p a) {x : Letters k A} (hx : x ∈ Fiber k g n) :
    lin a x ∈ Fiber k g' (n+p) := by
  change Finsupp.linearCombination k a x ∈ _
  rw [Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply fiber_iff.mpr
  intro j hj
  rw [ha i j hj,(fiber_iff.mp hx) i hi]

theorem LinearInverse.back_chain_all {T : LinearInverse k A B} {g : A → ℤ} {g' : B → ℤ}
    {da : LRows k A A} {db : LRows k B B} {r : LRows k A B}
    (H : T.Valid g g' da db r) (x : Letters k B) :
    lin da (lin T.back x) = lin T.back (lin db x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i t => simp only [lin,Finsupp.linearCombination_single,map_smul,H.back_chain i]

theorem LinearInverse.back_source_all {T : LinearInverse k A B} {g : A → ℤ} {g' : B → ℤ}
    {da : LRows k A A} {db : LRows k B B} {r : LRows k A B}
    (H : T.Valid g g' da db r) (x : Letters k A) :
    lin T.back (lin r x) - x = lin da (lin T.homA x) + lin T.homA (lin da x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,add_sub_add_comm,hx,hy]; abel
  | single i t =>
    rw [show Finsupp.single i t = t • Finsupp.single i (1:k) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]]
    simp only [map_smul,← smul_sub,← smul_add,lin,Finsupp.linearCombination_single,one_smul]
    exact congrArg (t • ·) (H.back_source i)

theorem LinearInverse.back_target_all {T : LinearInverse k A B} {g : A → ℤ} {g' : B → ℤ}
    {da : LRows k A A} {db : LRows k B B} {r : LRows k A B}
    (H : T.Valid g g' da db r) (x : Letters k B) :
    lin r (lin T.back x) - x = lin db (lin T.homB x) + lin T.homB (lin db x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,add_sub_add_comm,hx,hy]; abel
  | single i t =>
    rw [show Finsupp.single i t = t • Finsupp.single i (1:k) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]]
    simp only [map_smul,← smul_sub,← smul_add,lin,Finsupp.linearCombination_single,one_smul]
    exact congrArg (t • ·) (H.back_target i)

theorem insert_on_letter (g : A → ℤ) (m : Ops k A) (x : Letters k A) :
    insertionBar g m (letter x) = letter (unary m x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single a t =>
    have sites : insertionSites [a] = [([], [a], [])] := rfl
    simp only [letter_single,insertionBar_word,map_smul,sites,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,Finsupp.linearCombination_single,unary]
    simp [insertAt,degree,koszulSign,word_nil]

theorem LinearInverse.level {T : LinearInverse k A B} {g : A → ℤ} {g' : B → ℤ}
    {a : Ops k A} {b : Ops k B} {q : List A → Letters k B}
    (H : T.Valid g g' (fun i => a [i]) (fun j => b [j]) (fun i => q [i]))
    (ha : ∀ i, a [i] = 0)
    (hq : Graded g g' 0 (fun i => q [i]))
    (hc : CoalChain g g' a b q) (n : ℤ) :
    LevelQuasi g g' q b n := by
  have E (x : Letters k A) : lin (fun i => a [i]) x = 0 := by
    rw [show (fun i => a [i]) = 0 from funext ha]
    rw [show lin (0 : LRows k A A) = 0 by ext i; simp [lin],LinearMap.zero_apply]
  have C (x : Letters k A) : unary b (unary q x) = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]
    | single i t =>
      rw [show Finsupp.single i t = t • Finsupp.single i (1:k) by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one]]
      simp only [map_smul]
      have eq := hc [i]
      have sites : insertionSites [i] = [([], [i], [])] := rfl
      rw [insertionBar_word,sites] at eq
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,insertAt,ha,
        map_zero,mul_zero,zero_mul,smul_zero,expand_singleton,insert_on_letter] at eq
      rw [unary_single]
      have er := congrArg (corestrict (k:=k) (A:=B)) eq
      have o : corestrict (letter (unary b (q [i]))) = unary b (q [i]) := by
        simpa only [LinearMap.comp_apply,LinearMap.id_apply] using
          LinearMap.congr_fun (HHBarMap.Model.corestrict_letter_id (k:=k) (A:=B)) (unary b (q [i]))
      rw [map_zero,o] at er
      rw [← er,smul_zero]
  constructor
  · intro x hx
    exact ⟨by simpa only [add_zero] using lin_fiber hq hx,C x⟩
  · intro x hx y hy e
    have E₀ := back_source_all H x
    have E₁ := back_chain_all H y
    change lin (fun i => q [i]) x = lin (fun j => b [j]) y at e
    simp only [E,map_zero,add_zero] at E₀
    rw [e,← E₁,E,zero_sub,neg_eq_zero] at E₀
    exact E₀
  · intro y hy h
    have p := lin_fiber H.back_grade hy
    have q := lin_fiber H.homB_grade hy
    have e := back_target_all H y
    change lin (fun j => b [j]) y = 0 at h
    rw [h,map_zero,add_zero,sub_eq_iff_eq_add,add_comm] at e
    exact ⟨_,by simpa only [add_zero] using p,_,q,e⟩

theorem cover_linear [Countable A] [Countable B] (x : LRows k A B) :
    Cover (fun L : Subfield k => ∃ x₀, linearRows L.subtype x₀ = x) := by
  refine Cover.imp (Cover.all (P:=fun i : A => fun L : Subfield k =>
    ∃ y, rowChange L.subtype B y = x i) (fun i => Cover.rows (x i))) ?_
  intro L H
  choose y hy using H
  exact ⟨y,funext hy⟩

theorem LinearInverse.cover [Countable A] [Countable B] (T : LinearInverse k A B) :
    Cover (fun L : Subfield k => ∃ T₀ : LinearInverse L A B, T₀.change L.subtype = T) := by
  refine Cover.imp ((cover_linear T.back).both
    ((cover_linear T.homA).both (cover_linear T.homB))) ?_
  rintro L ⟨⟨b,hb⟩,⟨x,hx⟩,⟨y,hy⟩⟩
  refine ⟨⟨b,x,y⟩,?_⟩
  cases T
  simp only [LinearInverse.change,hb,hx,hy]

#print axioms cover_linear
#print axioms LinearInverse.cover
#print axioms lin_fiber
#print axioms LinearInverse.level
#print axioms lin_apply
#print axioms graded_iff
#print axioms LinearInverse.change_iff
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
