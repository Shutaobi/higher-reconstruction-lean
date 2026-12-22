import HigherReconstruction.GZLiteralFiniteCut
import HigherReconstruction.GZChart
import HigherReconstruction.QDProject

/-! Exact finite-cut description of the closure of one marked vertex
ideal in the literal completed path coordinates. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal.VertexClosure
open CompletedQuotient CompletedGinzburg
open CompletedPathProduct
open scoped Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

private theorem cut_delta (c : k) (u w s : List J) :
    sumCuts (fun l r => if l = u ∧ r = w then c else 0) s =
      if s = u ++ w then c else 0 := by
  induction u generalizing s with
  | nil =>
      rw [sumCuts_only_first]
      · simp
      · intro l r hl; simp [hl]
  | cons a u ih =>
      cases s with
      | nil => simp [sumCuts]
      | cons b s =>
          rw [sumCuts]
          have hnil : ([] : List J) ≠ a :: u := by simp
          simp only [hnil, false_and, if_false, zero_add]
          by_cases h : b = a
          · subst b
            simpa only [List.cons.injEq, true_and, List.cons_append] using ih s
          · have ez : sumCuts (fun l r => if b :: l = a :: u ∧ r = w then c else 0) s =
                sumCuts (fun _ _ => 0) s := by
                apply sumCuts_congr; intro l r _; simp [h]
            rw [ez, sumCuts_zero]; simp [h]

def word (v : I) (s : List J) : Arr k I J :=
  fun i w => if i = v ∧ w = s then 1 else 0

theorem word_valid {v : I} {s : List J} (h : q.Composable v s) :
    word (k:=k) v s ∈ coeffs q k := by
  intro i w hn
  unfold word
  rw [if_neg]
  rintro ⟨rfl,rfl⟩
  exact hn h

theorem word_mul (i : I) (l r : List J) :
    mul q (word (k:=k) i l) (word (finish q i l) r) = word i (l ++ r) := by
  funext v s
  by_cases h : v = i
  · subst v
    change sumCuts (fun a b => word i l i a * word (finish q i l) r (finish q i a) b) s = _
    rw [sumCuts_congr (g:=fun a b => if a = l ∧ b = r then (1:k) else 0) s]
    · simpa [word] using cut_delta (1:k) l r s
    · intro a b _
      by_cases h : a = l
      · subst a; simp [word]
      · simp [word,h]
  · change sumCuts (fun a b => word i l v a * word (finish q i l) r (finish q v a) b) s = _
    rw [sumCuts_congr (g:=fun _ _ => 0) s, sumCuts_zero]
    · simp [word,h]
    · intro a b _; simp [word,h]

private theorem marked_split (e : I) (p : q.Path) (h : q.Visits e p) :
    ∃ l r, p.arrows = l ++ r ∧ finish q p.start l = e := by
  rcases h with h | ⟨a,ha,he⟩
  · exact ⟨[],p.arrows,rfl,h⟩
  · obtain ⟨l,r,hr⟩ := List.append_of_mem ha
    refine ⟨l ++ [a],r,?_,?_⟩
    · simpa [List.append_assoc] using hr
    · rw [finish_append]; simpa [finish] using he

def vertexPieces (e : I) : Submodule k (Arr k I J) :=
  Submodule.span k { z | ∃ x ∈ coeffs q k, ∃ y ∈ coeffs q k,
    z = mul q x (mul q (word (k:=k) e []) y) }

theorem visiting_word_mem (e : I) (p : q.Path) (h : q.Visits e p) :
    word (k:=k) p.start p.arrows ∈ vertexPieces (k:=k) q e := by
  obtain ⟨l,r,hr,he⟩ := marked_split q e p h
  have hcomp := (composable_append q p.start l r).mp (hr ▸ p.valid)
  have hy : q.Composable e r := he ▸ hcomp.2
  apply Submodule.subset_span
  refine ⟨word p.start l,word_valid q hcomp.1,word e r,word_valid q hy,?_⟩
  rw [hr, show mul q (word (k:=k) e []) (word e r) = word e r by
    exact word_mul q e [] r, ← he,word_mul]

theorem surviving_zero (e : I) (p : q.Path) (h : ¬ q.Visits e p)
    {z : Arr k I J} (hz : z ∈ vertexPieces (k:=k) q e) : z p.start p.arrows = 0 := by
  change z ∈ Submodule.span k _ at hz
  refine Submodule.span_induction ?_ rfl ?_ ?_ hz
  · rintro _ ⟨x,_,y,_,rfl⟩
    have ha := (avoids_not_visits q e p).mpr h
    change sumCuts (fun a b => x p.start a * mul q (word (k:=k) e []) y (finish q p.start a) b) p.arrows = _
    rw [sumCuts_congr (g:=fun _ _ => 0) p.arrows,sumCuts_zero]
    intro a b hab
    have hb := ((avoid_append q e p.start a b).mp (hab.symm ▸ ha)).2.1
    change _ * sumCuts (fun l r => word e [] (finish q p.start a) l * y (finish q (finish q p.start a) l) r) b = _
    rw [sumCuts_congr (g:=fun _ _ => 0) b,sumCuts_zero,mul_zero]
    intro l r _
    simp [word,hb]
  · intro x y _ _ hx hy
    change x _ _ + y _ _ = 0
    rw [hx,hy,add_zero]
  · intro c x _ hx
    change c * x _ _ = 0
    rw [hx,mul_zero]

def sameCut (n : ℕ) (x y : Arr k I J) : Prop :=
  ∀ p : Short q n, x p.val.start p.val.arrows = y p.val.start p.val.arrows

private theorem path_coord_injective {p r : q.Path} (hv : p.start = r.start)
    (hw : p.arrows = r.arrows) : p = r := by
  cases p; cases r; simp only at hv hw; subst_vars; rfl

private theorem finite_cut_approx [Fintype I] [Fintype J]
    (e : I) (x : Arr k I J)
    (hx : ∀ p : q.Path, ¬q.Visits e p → x p.start p.arrows = 0) (n : ℕ) :
    ∃ y ∈ vertexPieces (k:=k) q e, sameCut q n y x := by
  letI := finite_short q n
  letI : Fintype (Short q n) := Fintype.ofFinite _
  let y : Arr k I J := ∑ p : Short q n, x p.val.start p.val.arrows •
    word p.val.start p.val.arrows
  refine ⟨y,?_,?_⟩
  · apply Submodule.sum_mem
    intro p _
    by_cases h : q.Visits e p.val
    · exact Submodule.smul_mem _ _ (visiting_word_mem q e p.val h)
    · rw [hx p.val h,zero_smul]
      exact Submodule.zero_mem _
  · intro p
    change (∑ r : Short q n, x r.val.start r.val.arrows • word r.val.start r.val.arrows)
        p.val.start p.val.arrows = _
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp [word]
    · intro r _ hn
      have hm : ¬(p.val.start = r.val.start ∧ p.val.arrows = r.val.arrows) :=
        fun h => hn (Subtype.ext (path_coord_injective q h.1 h.2).symm)
      simp [word,hm]
    · simp

/-- For every literal coefficient array, belonging to the closure in the
finite-length cut topology of finite sums of marked-vertex sandwiches is
equivalent to vanishing on the actual surviving paths. No uncompleted
ideal is asserted closed. -/
theorem finite_cut_closure [Fintype I] [Fintype J]
    (e : I) (x : Arr k I J) :
    (∀ n, ∃ y ∈ vertexPieces (k:=k) q e, sameCut q n y x) ↔
      ∀ p : q.Path, ¬q.Visits e p → x p.start p.arrows = 0 := by
  constructor
  · intro hr p hp
    obtain ⟨y,hm,he⟩ := hr p.arrows.length
    exact (he ⟨p,le_rfl⟩).symm.trans (surviving_zero q e p hp hm)
  · exact finite_cut_approx q e x

theorem full_path_eval (f : q.Path → k) (p : q.Path) :
    HigherReconstruction.PCDual.GZ.full q f p.start p.arrows = f p := by
  unfold HigherReconstruction.PCDual.GZ.full
  rw [dif_pos p.valid]

/-- The literal survivor-coordinate restriction has the finite-cut closure
of the marked-vertex sandwiches as its ordinary path kernel. -/
theorem native_projection_kernel [Fintype I] [Fintype J] (e : I) (f : q.Path → k) :
    (∀ n, ∃ y ∈ vertexPieces (k:=k) q e,
      sameCut q n y (HigherReconstruction.PCDual.GZ.full q f)) ↔
      (fun p : q.Miss e => f p.val) = 0 := by
  rw [finite_cut_closure]
  constructor
  · intro h
    funext p
    simpa only [full_path_eval] using h p.val p.property
  · intro h p hp
    rw [full_path_eval]
    exact congrFun h ⟨p,hp⟩

open HigherReconstruction.CompletedFiltration in
open HigherReconstruction.CompletedQuotient in
/-- On the actual h-adjoined deletion model, the kernel criterion tests
its literal zero-h coordinate, not a replacement projection. -/
theorem actual_zero_h_kernel [Fintype I] [Fintype J] (e : I)
    {V : Type u} [AddCommGroup V] [Module k V]
    {A : Discrete k V} {D : Pointed A}
    (M : HigherReconstruction.PCDual.Path.Model q e D)
    (x : D.corners.pieces.Total) :
    M.project.f x = 0 ↔
      ∀ n, ∃ y ∈ vertexPieces (k:=k) q e,
        sameCut q n y (HigherReconstruction.PCDual.GZ.full q
          (fun p => x 0 (M.b p))) := by
  rw [native_projection_kernel]
  have h : M.project.f x = fun p : q.Miss e => x 0 (M.b p.val) :=
    funext (M.project_coeff x)
  rw [h]

#print axioms word_mul
#print axioms visiting_word_mem
#print axioms surviving_zero
#print axioms finite_cut_closure
#print axioms native_projection_kernel
#print axioms actual_zero_h_kernel
end HigherReconstruction.PCDual.GZ.Literal.VertexClosure
