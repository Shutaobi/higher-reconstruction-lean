import HigherReconstruction.OddRoofBrace
import HigherReconstruction.HHBarCharTaylor
import HigherReconstruction.HHBarCharComplex
import HigherReconstruction.HHBarCharBiCocycle
import HigherReconstruction.HHBarCharBiContract

/-! The unary brace from all cuts is exactly composition followed by
projection under the project's existing Taylor/coderivation equivalence.
Both the nullary operator and all nonempty marked blocks are included. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}
set_option maxHeartbeats 600000

private theorem split_init (w : List A) :
    splits w = ([],w) :: ((splits w).filter fun lr => !lr.1.isEmpty) := by
  cases w with
  | nil => rfl
  | cons a w =>
    rw [splits,List.filter_cons_of_neg (by simp),List.filter_eq_self.mpr (by
      intro lr h
      obtain ⟨⟨l,r⟩,_,rfl⟩ := List.mem_map.mp h
      rfl)]

theorem separate {M : Type*} [AddCommGroup M] (w : List A) (F : ThreePieces A → M) :
    ((allCuts w).map F).sum =
      ((splits w).map fun lr => F (lr.1,[],lr.2)).sum +
        ((insertionSites w).map F).sum := by
  unfold allCuts insertionSites
  generalize splits w = L
  induction L with
  | nil => simp
  | cons c L ih =>
    obtain ⟨l,r⟩ := c
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,
      List.sum_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    have e : ((splits r).map (fun s => (l,s.1,s.2))) =
        (l,[],r) :: (((splits r).filter fun s => !s.1.isEmpty).map (fun s => (l,s.1,s.2))) :=
      congrArg (List.map (fun s => (l,s.1,s.2))) (split_init r)
    simp only [e,List.map_cons,List.sum_cons]
    abel

theorem put_splits (g : A → ℤ) (p : ℤ) (x : Letters k A) (w : List A) :
    put g p x (word w) = ((splits w).map fun lr =>
      signOp g p (word lr.1) * letter x * word lr.2).sum := by
  induction w with
  | nil => simp [put_one,splits,word_nil,signOp_one]
  | cons a w ih =>
    rw [put_cons,ih,splits,List.map_cons,List.sum_cons,List.map_map]
    simp only [word_nil,signOp_one,one_mul]
    apply congrArg (letter x * word (a::w) + ·)
    let L : Module.End k (Words k A) := koszulSign k (p*g a) • LinearMap.mul k _ (word [a])
    change L _ = _
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,r⟩ _
    simp only [L,Function.comp_apply,LinearMap.smul_apply,LinearMap.mul_apply']
    rw [show word (k:=k) (a::l) = word [a] * word l from word_append [a] l,sign_prepend,
      smul_mul_assoc,smul_mul_assoc]
    simp only [mul_assoc]

theorem pack_cuts (g : A → ℤ) (p : ℤ) (f : Co k A) (w : List A) :
    pack g p f (word w) = ((allCuts w).map (markAt LinearMap.id (signOp g p) f)).sum := by
  rw [pack,LinearMap.add_apply,marked_word,put_splits,separate]
  rfl

theorem read_insert (D : Characteristic.Op k A) (l r : List A) (x : Letters k A) :
    corestrict (D (word l * letter x * word r)) =
      Finsupp.linearCombination k (fun a => Characteristic.read D (l ++ a::r)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,mul_add,add_mul,map_add,map_add,hx,hy,map_add]
  | single a c =>
    rw [Finsupp.linearCombination_single,letter_single,mul_smul_comm,smul_mul_assoc,
      map_smul,map_smul,← word_append,← word_append,List.append_assoc,List.singleton_append]
    rfl

theorem read_comp (D : Characteristic.Op k A) (h : Co k A) (q : ℤ) :
    Characteristic.read (D.comp (pack g q h)) = brace g (Characteristic.read D) [(q,h)] := by
  funext w
  rw [Characteristic.read,LinearMap.comp_apply,pack_cuts,map_list_sum,map_list_sum,List.map_map,List.map_map]
  simp only [brace,aux,zero_add,Function.comp_def,markAt,signOp_word,LinearMap.id_apply,
    smul_mul_assoc,map_smul,read_insert]

theorem read_bracket (f h : Co k A) (g : A → ℤ) (p q : ℤ) :
    Characteristic.read (Characteristic.comm p q (pack g p f) (pack g q h)) = bracket g p q f h := by
  have e (D E : Characteristic.Op k A) (s : k) :
      Characteristic.read (D - s • E) = Characteristic.read D - s • Characteristic.read E := by
    funext w
    simp only [Characteristic.read,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
      Pi.sub_apply,Pi.smul_apply]
  rw [Characteristic.comm,e,read_comp,read_comp,pack_read,pack_read]
  rfl

theorem bracket_form {f h : Co k A} (hf : ArrayGraded g p f) (hh : ArrayGraded g q h) :
    ArrayGraded g (p+q) (bracket g p q f h) := by
  rw [← read_bracket]
  exact ((pack_form hf).comm (pack_form hh)).read_grade

theorem read_differential (D : AlgebraBar k g) (f : Co k A) (p : ℤ) :
    Characteristic.read (D.diff p (pack g p f)) = differential g (Characteristic.read D.b) p f := by
  rw [differential,← read_bracket,D.form.read_pack,Characteristic.comm,one_mul,D.diff_eq]

theorem differential_square (D : AlgebraBar k g) {f : Co k A} (hf : ArrayGraded g p f) :
    differential g (Characteristic.read D.b) (p+1) (differential g (Characteristic.read D.b) p f) = 0 := by
  rw [← read_differential,← read_differential,(D.diff_form (pack_form hf)).read_pack,
    D.diff_square]
  funext w; exact map_zero corestrict

#print axioms pack_cuts
#print axioms read_bracket
#print axioms bracket_form
#print axioms differential_square
end HigherReconstruction.OddRoof.Taylor

/-! Normalization for the actual Hochschild differential. The inner faces
are the tagged-unit calculation of BarNormalizedDefect. The two *outer*
faces come from deconcatenation; no vanishing of the arity-zero coefficient
is assumed. In particular on [unit] the two outer faces cancel each other. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}
set_option maxHeartbeats 600000

open HigherReconstruction.BarNormalizedDefect
open HigherReconstruction.Characteristic.DiagonalBar
variable {u : A} {f : Taylor.Co k A} {D : RawDG k g}

theorem core_word (g : A → ℤ) (p : ℤ) (f : Taylor.Co k A) (w : List A) :
    corestrict (pack g p f (word w)) = f w :=
  congrFun (pack_read g p f) w

theorem nonempty_insertion (g : A → ℤ) (p : ℤ) (f : Taylor.Co k A)
    (l r : List A) (x : Letters k A) :
    corestrict (pack g p f (word l * letter x * word r)) =
      taylor f (word l * letter x * word r) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,mul_add,add_mul,map_add,map_add,map_add,hx,hy]
  | single a c =>
    rw [letter_single,mul_smul_comm,smul_mul_assoc,map_smul,map_smul,map_smul,
      ← word_append,← word_append,core_word,taylor_word]
    cases l <;> rfl

theorem inner_faces (g : A → ℤ) (p : ℤ) (f b : Taylor.Co k A) (w : List A) :
    corestrict (pack g p f (insertionBar g b (word w))) = taylor f (insertionBar g b (word w)) := by
  rw [insertionBar_word,map_list_sum,map_list_sum,map_list_sum,List.map_map,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ _
  simp only [Function.comp_apply,insertAt,map_smul,nonempty_insertion]

/-- Raw data, not a Hochschild closure input. -/
structure UnitalZero (D : RawDG k g) (u : A) : Prop where
  degree : g u = -1
  zero : D.d = 0
  left : ∀ x, D.mul (letter₀ k u) x = x
  right : ∀ x, D.mul x (letter₀ k u) = x

theorem UnitalZero.ops (h : UnitalZero D u) : UnitOps g u D.m where
  degree_unit := h.degree
  unary_zero i := by rw [RawDG.m,h.zero,LinearMap.zero_apply,neg_zero]
  unit_left i := by
    change koszulSign k (g u) • D.mul (letter₀ k u) (letter₀ k i) = _
    rw [h.degree,sign_neg_one,neg_one_smul,h.left]
  unit_right i := by
    change koszulSign k (g i) • D.mul (letter₀ k i) (letter₀ k u) = _
    rw [h.right]
  higher_zero w _ hw := D.higher w hw

theorem left_face (h : UnitalZero D u) (nf : norm u f) (p : ℤ) (L R : List A) :
    conv D (((θ g 1).comp corestrict).comp (signOp g p)) (corestrict.comp (pack g p f))
      (word (L ++ u::R)) = if L.isEmpty then koszulSign k p • f (L++R) else 0 := by
  rw [charge,conv_scale,LinearMap.smul_apply]
  have eval (a : A) (w : List A) :
      conv D ((θ g (p+1)).comp corestrict) (corestrict.comp (pack g p f)) (word (a::w)) =
      D.mul (θ g (p+1) (letter₀ k a)) (f w) := by
    rw [show word (k:=k) (a::w) = letter (letter₀ k a)*word w by
      rw [letter₀,letter_single,one_smul,← word_append,List.singleton_append],
      conv_first,LinearMap.comp_apply,core_word]
  cases L with
  | nil =>
    simp only [List.nil_append,List.isEmpty_nil,if_true,eval,theta_grade _ (atom_grade g u),
      h.degree,neg_add_cancel,mul_zero,sign_zero,one_smul,h.left]
  | cons a l =>
    rw [List.cons_append,eval,nf _ (List.mem_append_right l List.mem_cons_self),map_zero,smul_zero]
    rfl

theorem right_face (h : UnitalZero D u) (nf : norm u f) (gf : ArrayGraded g p f)
    (L R : List A) :
    conv D (((θ g 1).comp corestrict).comp (pack g p f)) corestrict
      (word (L ++ u::R)) =
    if R.isEmpty then -(koszulSign k p • (koszulSign k (degree g L) • f (L++R))) else 0 := by
  have eval (w : List A) (a : A) :
      conv D (((θ g 1).comp corestrict).comp (pack g p f)) corestrict
        (word (w++[a])) = D.mul (θ g 1 (f w)) (letter₀ k a) := by
    rw [word_append,show word (k:=k) [a] = letter (letter₀ k a) by
      rw [letter₀,letter_single,one_smul],conv_last,LinearMap.comp_apply,
      LinearMap.comp_apply,core_word]
  induction R using List.reverseRecOn with
  | nil =>
    rw [eval,h.right,theta_grade _ (show Grade g (degree g L+p) (f L) from gf L),
      one_mul,← neg_sign,neg_smul,koszulSign_add,mul_smul,smul_comm,List.append_nil]
    rfl
  | append_singleton r a _ =>
    rw [← List.cons_append,← List.append_assoc,eval,nf _ (List.mem_append_right L List.mem_cons_self),
      map_zero,map_zero,LinearMap.zero_apply]
    simp

theorem outer_faces (h : UnitalZero D u) (nf : norm u f) (gf : ArrayGraded g p f)
    (L R : List A) :
    corestrict (D.b (pack g p f (word (L ++ u::R)))) =
      koszulSign k p • taylor f (D.b (word (L ++ u::R))) := by
  change D.project (pack g p f (word (L++u::R))) = koszulSign k p •
    taylor f (insertionBar g D.m (word (L++u::R)))
  rw [project_formula,h.zero,LinearMap.zero_apply,neg_zero,zero_sub,
    conv_relative D (pack_form gf),right_face h nf gf,left_face h nf,
    source_unit_projection f g D.m u (fun w hw _ => nf w hw) h.ops]
  cases L <;> cases R <;>
    simp only [List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,zero_add,add_zero,neg_zero,degree,List.map_nil,
      List.sum_nil,sign_zero,one_smul,smul_zero,smul_neg,add_neg_cancel,neg_add_cancel,neg_neg]

theorem norm.differential (nf : norm u f) (gf : ArrayGraded g p f)
    (h : UnitalZero D u) : norm u (Taylor.differential g D.m p f) := by
  intro w hw
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hw
  rw [← D.b_read]
  change Taylor.differential g (Characteristic.read D.bar.b) p f (L++u::R) = 0
  rw [← read_differential,Characteristic.read,AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,map_sub,map_smul]
  change corestrict (D.b (pack g p f (word (L++u::R)))) -
    koszulSign k p • corestrict (pack g p f (insertionBar g D.m (word (L++u::R)))) = 0
  rw [inner_faces,outer_faces h nf gf]
  exact sub_self _

#print axioms inner_faces
#print axioms left_face
#print axioms right_face
#print axioms outer_faces
#print axioms norm.differential
end HigherReconstruction.OddRoof.Taylor
