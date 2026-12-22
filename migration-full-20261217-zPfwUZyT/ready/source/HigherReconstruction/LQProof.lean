import HigherReconstruction.LOProof
import HigherReconstruction.LMOpened
/-! The objectwise bar equation is naturally stated on composable
strings. Extending all mixed operations by zero outside these strings
is essential: zero on the input string alone does not imply zero of a
tensor expansion. Here we prove the cogenerator statement by pulling
back every surviving target path through its actual Taylor blocks.
No finiteness hypothesis or quasi-equivalence is used. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

namespace Composable
variable {O : Type z} {H : Incidence A O} {G : Incidence B O}
    {F : List A → Letters k B} {m : Ops k A} {n : Ops k B}
    {g : A → ℤ} {h : B → ℤ}

def Off {S T : Type*} (J : Incidence S O) (f : List S → Letters k T) : Prop :=
  ∀ w, (¬ ∃ i j, J.Path i j w) → f w = 0

def Reflects (H : Incidence A O) (G : Incidence B O) (w : List A) (p : List B) : Prop :=
  ∀ i j, G.Path i j p → H.Path i j w

theorem cut {p q : List B} {i j : O} (v : G.Path i j (p++q)) :
    ∃ t, G.Path i t p ∧ G.Path t j q := by
  induction p generalizing i with
  | nil => exact ⟨i,.nil _,v⟩
  | cons b p ih =>
    cases v with
    | cons h₁ h₂ t =>
      obtain ⟨l,e,f⟩ := ih t
      exact ⟨l,.cons h₁ h₂ e,f⟩

theorem join {l r : List A} {p q : List B}
    (s : Reflects H G l p) (t : Reflects H G r q) :
    Reflects H G (l++r) (p++q) := by
  intro i j e
  obtain ⟨v,a,b⟩ := cut e
  exact path_join (s i v a) (t v j b)

theorem single (ft : IncidenceRow H G F) (fo : Off H F) (w : List A) :
    letter (F w) ∈ Supported k (Reflects H G w) := by
  refine supported_imp (word_slot (F w)) ?_
  rintro _ ⟨u,hu,rfl⟩ i j p
  have ex : ∃ i j, H.Path i j w := by
    by_contra e
    rw [fo w e] at hu
    simp at hu
  obtain ⟨x,y,v⟩ := ex
  obtain ⟨r,s⟩ := ft v u hu
  cases p with
  | cons a b t =>
    cases t
    rw [← a,← b,r,s]
    exact v

theorem blocks (ft : IncidenceRow H G F) (fo : Off H F) (p : List (List A)) :
    (p.map (letter ∘ F)).prod ∈ Supported k (Reflects H G p.flatten) := by
  induction p with
  | nil =>
    rw [List.map_nil,List.prod_nil,← word_nil]
    apply supported_word
    intro i j p
    cases p
    exact .nil _
  | cons w p ih =>
    simp only [List.map_cons,List.prod_cons,Function.comp_apply,List.flatten_cons]
    exact supported_mul (single ft fo w) ih fun _ _ => join

theorem original (H : Incidence A O) (w : List A) :
    word (k:=k) w ∈ Supported k (Reflects H H w) :=
  supported_word (fun _ _ p => p)

theorem inserted (mt : IncidenceRow H H m) (mo : Off H m) (g : A → ℤ) (l u r : List A) :
    insertAt g m (l,u,r) ∈ Supported k (Reflects H H (l++u++r)) := by
  have hx : word l * letter (m u) ∈ Supported k (Reflects H H (l++u)) :=
    supported_mul (original H l) (single mt mo u) (fun _ _ => join)
  exact Submodule.smul_mem _ _ (supported_mul hx (original H r) (fun _ _ => join))

theorem dead {T : Type*} {f : List B → Letters k T} (fo : Off G f)
    {w : List A} (bad : ¬ ∃ i j, H.Path i j w)
    {v : Words k B} (s : v ∈ Supported k (Reflects H G w)) : taylor f v = 0 := by
  refine linear_kill _ ?_ s
  intro p hp
  rw [taylor_word]
  cases p with
  | nil => rfl
  | cons b p =>
    apply fo
    rintro ⟨i,j,q⟩
    exact bad ⟨i,j,hp _ _ q⟩

theorem off_first (ft : IncidenceRow H G F) (fo : Off H F) (no : Off G n)
    {w : List A} (bad : ¬ ∃ i j, H.Path i j w) :
    taylor n (expand F (word w)) = 0 := by
  rw [expand_word,map_list_sum]
  apply List.sum_eq_zero
  intro _ e
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp e
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact dead no bad ((cut_blocks hp).1 ▸ blocks ft fo p)

theorem off_second (mt : IncidenceRow H H m) (mo : Off H m) (fo : Off H F)
    (g : A → ℤ) {w : List A} (bad : ¬ ∃ i j, H.Path i j w) :
    taylor F (insertionBar g m (word w)) = 0 := by
  rw [insertionBar_word,map_list_sum]
  apply List.sum_eq_zero
  intro _ e
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp e
  obtain ⟨⟨l,u,r⟩,p,rfl⟩ := List.mem_map.mp h
  exact dead fo bad ((mem_insertionSites.mp p).1 ▸ inserted mt mo g l u r)

/-- Only the literal cogenerator identity on composable nonempty
strings. In particular neither the all-word chain law nor any equation
at a zero morphism of a padded incident block is a premise. -/
def Rows (H : Incidence A O) (g : A → ℤ) (m : Ops k A) (n : Ops k B)
    (F : List A → Letters k B) : Prop :=
  ∀ ⦃i j w⦄, H.Path i j w → w ≠ [] →
    taylor F (insertionBar g m (word w)) = taylor n (expand F (word w))

theorem on_words (mt : IncidenceRow H H m) (mo : Off H m) (ft : IncidenceRow H G F)
    (fo : Off H F) (no : Off G n)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (F w).support, h b = degree g w)
    (q : Rows H g m n F) : CoalChain g h m n F := by
  have core : corestrict.comp (defect (expand F) (insertionBar g m) (insertionBar h n)) = 0 := by
    apply HHBarMap.ext_word
    intro w
    rw [LinearMap.comp_apply,defect,LinearMap.sub_apply,LinearMap.comp_apply,
        LinearMap.comp_apply,map_sub,LinearMap.zero_apply]
    have left := LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion h n)
      (expand F (word w))
    have right := LinearMap.congr_fun (corestrict_expand F) (insertionBar g m (word w))
    rw [LinearMap.comp_apply] at left right
    rw [left,right]
    by_cases ww : w = []
    · subst w
      rw [expand_empty,← word_nil,taylor_word,insertionBar_word]
      simp [insertionSites,splits]
    by_cases ex : ∃ i j, H.Path i j w
    · obtain ⟨i,j,hp⟩ := ex
      exact sub_eq_zero.mpr (q hp ww).symm
    · rw [off_first ft fo no ex,off_second mt mo fo g ex,sub_zero]
  have eq := (corestrict_defect_iff F g h grade (insertion_odd g m) (insertion_odd h n)).mp core
  intro w
  exact (LinearMap.congr_fun eq (word w)).symm

#print axioms on_words
end Composable

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! A mixed Taylor functor only needs to be specified as actual
graded Hom elements on nonempty, composable strings. Coordinates
outside the string incidence are forced to be zero, not supplied as
additional hypotheses on the external COS functor. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Composable

theorem ends {i j r s : O} {w : List A} (p : H.Path i j w) (q : H.Path r s w)
    (ne : w ≠ []) : i = r ∧ j = s := by
  induction p generalizing r s with
  | nil => exact (ne rfl).elim
  | @cons i t j a w hi ht p ih =>
    cases q with
    | @cons _ u _ _ _ hr hu q =>
      refine ⟨hi.symm.trans hr,?_⟩
      by_cases e : w = []
      · subst w
        cases p
        cases q
        exact ht.symm.trans hu
      · exact (ih q e).2

theorem off_grid (D : Grid C objects) : Off D.inc D.raw := by
  intro w h
  match w with
  | [] => rfl
  | [a] =>
    exact (h ⟨_,_,.cons rfl rfl (.nil _)⟩).elim
  | [⟨(i,j,p),a⟩,⟨(l,r,q),b⟩] =>
    have z : l ≠ j := by
      rintro rfl
      exact h ⟨i,r,.cons rfl rfl (.cons rfl rfl (.nil _))⟩
    simp only [Grid.raw,Grid.prodAt,dif_neg z]
  | _::_::_::_ => rfl

theorem placed_grid (D : Grid C objects) {x y : O} {n : ℤ}
    (v : cell C objects x y n) (s : D.Key) (hs : s ∈ (D.put x y n v).support) :
    s.1 = (x,y,n) := by
  rw [Grid.put,LinearMap.comp_apply,Finsupp.lmapDomain_apply] at hs
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
  rfl

abbrev HomRows (H : Incidence A O) (g : A → ℤ) (C : Category.{0,0,1} k)
    (objects : O → C.Obj) :=
  ∀ (w : List A) (i j : O), H.Path i j w → w ≠ [] → cell C objects i j (degree g w+1)

variable (D : Grid C objects) (f : HomRows H g C objects)
def encode (w : List A) : Letters k D.Key :=
  if h : ∃ i j, H.Path i j w ∧ w ≠ [] then
    D.put h.choose h.choose_spec.choose (degree g w + 1)
      (f w _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2)
  else 0

theorem encode_on {w : List A} {i j : O} (p : H.Path i j w) (ne : w ≠ []) :
    encode D f w = D.put i j (degree g w+1) (f w i j p ne) := by
  have h : ∃ i j, H.Path i j w ∧ w ≠ [] := ⟨i,j,p,ne⟩
  rw [encode,dif_pos h]
  obtain ⟨r,s⟩ := ends p h.choose_spec.choose_spec.1 ne
  subst i
  subst j
  rfl

theorem encode_off : Off H (encode D f) := by
  intro w h
  have z : ¬ ∃ i j, H.Path i j w ∧ w ≠ [] := by
    rintro ⟨i,j,t,_⟩; exact h ⟨i,j,t⟩
  rw [encode,dif_neg z]

theorem encode_empty : encode D f [] = 0 := by simp [encode]

theorem encode_typed : IncidenceRow H D.inc (encode D f) := by
  intro w i j p s hs
  by_cases ne : w = []
  · subst w
    rw [encode_empty] at hs
    simp at hs
  rw [encode_on D f p ne] at hs
  exact ⟨congrArg Prod.fst (placed_grid D _ _ hs),
    congrArg (fun z => z.2.1) (placed_grid D _ _ hs)⟩

theorem encode_grade (w : List A) (ne : w ≠ []) (s : D.Key)
    (hs : s ∈ (encode D f w).support) : D.g s = degree g w := by
  by_cases ex : ∃ i j, H.Path i j w
  · obtain ⟨i,j,p⟩ := ex
    rw [encode_on D f p ne] at hs
    rw [Grid.g,placed_grid D _ _ hs]
    simp
  · rw [encode_off D f w ex] at hs
    simp at hs

#print axioms off_grid
#print axioms encode_typed
#print axioms encode_grade
end Composable

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! The unary map on each homogeneous Hom is read from those same
Taylor entries. The arity-one equation makes it a cycle map, and the
chosen literal identity fixes its unit. No equality of independent
strictifications on unrelated sources is used. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

open Characteristic.Unfold
namespace Composable
variable (D : Grid C objects) (f : HomRows H g C objects)

abbrev labels (H : Incidence A O) (g : A → ℤ) (i j : O) : HomLabel H i j → ℤ :=
  g ∘ Subtype.val

def firstMap (i j : O) (n : ℤ) :
    (zeroCode k (labels H g i j)).X n →ₗ[k] cell C objects i j n :=
  (D.read i j n).comp ((unary (encode D f)).comp
    ((mixed H i j).comp (Fiber k (labels H g i j) (n-1)).subtype))

theorem first_put (i j : O) (n : ℤ) (v : (zeroCode k (labels H g i j)).X n) :
    unary (encode D f) (mixed H i j v.val) = D.put i j n (firstMap D f i j n v) := by
  symm
  apply D.put_read
  have bound : unary (encode D f) (mixed H i j v.val) ∈
      Finsupp.supported k k {s : D.Key | s.1=(i,j,n)} := by
    apply combination_mem
    intro a ha
    rw [mixed,Finsupp.lmapDomain_apply] at ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    have d : g b.val = n-1 := fiber_iff.mp v.property b hb
    have p : H.Path i j [b.val] := .cons b.property.1 b.property.2 (.nil _)
    refine (Finsupp.mem_supported k _).mpr ?_
    intro s hs
    have t := encode_typed D f p s hs
    have e := encode_grade D f [b.val] (by simp) s hs
    simp only [Grid.g,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,d] at e
    exact Prod.ext t.1 (Prod.ext t.2 (show s.1.2.2 = n by omega))
  exact fun s hs => (Finsupp.mem_supported k _).mp bound hs

theorem first_zero (w : Objectwise H g u m) (q : Rows H g m D.raw (encode D f))
    (a : A) : unary D.raw (encode D f [a]) = 0 := by
  have e := q (show H.Path (H.source a) (H.target a) [a] from .cons rfl rfl (.nil _)) (by simp)
  have z : insertionBar g m (word [a]) = 0 := by
    simp [insertionBar_word,insertionSites,splits,insertAt,w.minimal.unary]
  have head := D.head (encode D f [a]) 1
  rw [mul_one,map_one,one_smul,show corestrict (1 : Words k D.Key) = 0 from corestrict_word [],
    map_zero,add_zero] at head
  rw [z,map_zero,expand_singleton,head] at e
  exact e.symm

theorem first_closed (w : Objectwise H g u m) (q : Rows H g m D.raw (encode D f))
    (i j : O) (n : ℤ) (v : (zeroCode k (labels H g i j)).X n) :
    (C.dg.hom (objects j) (objects i)).d n (firstMap D f i j n v) = 0 := by
  have z (t : Letters k A) : unary D.raw (unary (encode D f) t) = 0 := by
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | single a r =>
      rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,
        map_smul,unary_single,map_smul,first_zero D f w q,smul_zero]
  have e := z (mixed H i j v.val)
  rw [first_put D f i j n v,D.differential] at e
  exact (D.read_put i j (n+1) _).symm.trans
    ((congrArg (D.read i j (n+1)) e).trans (map_zero _))

def firstChain (w : Objectwise H g u m) (q : Rows H g m D.raw (encode D f))
    (i j : O) : Chain (zeroCode k (labels H g i j)) (C.dg.hom (objects j) (objects i)) where
  app := firstMap D f i j
  comm n v := (first_closed D f w q i j n v).trans (map_zero (firstMap D f i j (n+1))).symm

theorem first_id (w : Objectwise H g u m)
    (e : ∀ i, encode D f [u i] = D.put i i 0 (C.dg.id (objects i))) (i : O) :
    firstMap D f i i 0
      (unitCell _ (w.corner_unit i) (w.corner_unit_degree i)) = C.dg.id (objects i) := by
  change D.read i i 0
    (unary (encode D f) (mixed H i i (Finsupp.single (w.corner_unit i) 1))) = _
  rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single]
  exact (congrArg (D.read i i 0) (e i)).trans (D.read_put i i 0 _)

#print axioms first_put
#print axioms firstChain
#print axioms first_id
end Composable

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Exact named input of the COS unit at the chosen category.
Each Taylor value is a genuine Hom element. Only the equation on
composable strings, strict units, and the usual quasi-isomorphism
condition on each first map remain. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Composable
variable (D : Grid C objects) (w : Objectwise H g u m)

structure UnitData (D : Grid C objects) (w : Objectwise H g u m) where
  f : HomRows H g C objects
  identity : ∀ i, encode D f [u i] = D.put i i 0 (C.dg.id (objects i))
  higher : ∀ (z : List A) (i j : O) (p : H.Path i j z) (ne : z ≠ []),
    (∃ x, u x ∈ z) → z.length ≠ 1 → f z i j p ne = 0
  rows : Rows H g m D.raw (encode D f)
  quasi : ∀ i j, Quasi (firstChain D f w rows i j)

namespace UnitData
variable {D : Grid C objects} {w : Objectwise H g u m} (Z : UnitData D w)

def family : UniversalFamily g u m w C objects where
  r := firstChain D Z.f w Z.rows
  quasi := Z.quasi
  strict_mark := first_id D Z.f w Z.identity

def whole : Whole D Z.family where
  F := encode D Z.f
  chain := on_words (H:=H) (G:=D.inc) (m:=m) (F:=encode D Z.f)
    (by intro z i j p a e; exact w.typed p a e) w.off
    (encode_typed D Z.f) (encode_off D Z.f) (off_grid D) (encode_grade D Z.f) Z.rows
  typed := encode_typed D Z.f
  grade := encode_grade D Z.f
  off := encode_off D Z.f
  none := encode_empty D Z.f
  strict z hu len := by
    by_cases p : ∃ i j, H.Path i j z
    · obtain ⟨i,j,p⟩ := p
      have ne : z ≠ [] := by
        rintro rfl
        simp at hu
      rw [encode_on D Z.f p ne,Z.higher z i j p ne hu len,map_zero]
    · exact encode_off D Z.f z p
  first := first_put D Z.f

theorem value (i j : O) (z : List A) (p : H.Path i j z) (ne : z ≠ []) :
    D.read i j (degree g z+1) (Z.whole.F z) = Z.f z i j p ne := by
  exact (congrArg (D.read i j _) (encode_on D Z.f p ne)).trans (D.read_put _ _ _ _)

#print axioms whole
#print axioms value
end UnitData
end Composable

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
variable {k A B O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
    {m : Ops k A} {n : Ops k B} {F : List A → Letters k B}

/-- LH 1.2.2 and COS (1.1) use b_i = −s m_i (s⁻¹)^⊗i. This is the simultaneous
negative on both tagged operation tables; the suspended Taylor rows
of a functor have degree zero and are unchanged. -/
theorem signed_insert (wgt : A → ℤ) (m : Ops k A) :
    insertionBar wgt (-m) = -insertionBar wgt m := by
  apply HHBarMap.ext_word
  intro w
  rw [LinearMap.neg_apply,insertionBar_word,insertionBar_word]
  generalize insertionSites w = l
  induction l with
  | nil => simp
  | cons p ps ih =>
    have neg : insertAt wgt (-m) p = -insertAt wgt m p := by
      simp only [insertAt,Pi.neg_apply,map_neg,mul_neg,neg_mul,smul_neg]
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,neg,ih]
    abel

theorem signed_taylor (m : Ops k A) : taylor (-m) = -taylor m := by
  apply HHBarMap.ext_word
  intro w
  cases w <;> simp [LinearMap.neg_apply,taylor_word]

theorem rows_neg_iff : Rows H g (-m) (-n) F ↔ Rows H g m n F := by
  constructor
  · intro q i j w p ne
    have b := q p ne
    rw [signed_insert,LinearMap.neg_apply,map_neg,signed_taylor,LinearMap.neg_apply] at b
    exact neg_injective b
  · intro q i j w p ne
    rw [signed_insert,LinearMap.neg_apply,map_neg,signed_taylor,LinearMap.neg_apply,q p ne]

#print axioms signed_insert
#print axioms signed_taylor
#print axioms rows_neg_iff
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end
