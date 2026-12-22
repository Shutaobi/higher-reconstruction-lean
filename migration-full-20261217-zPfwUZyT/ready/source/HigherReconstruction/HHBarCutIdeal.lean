import HigherReconstruction.HHBarHZero

/-!
# §4: the two-sided dg ideal for good truncation

The integer c is the bottom *unsuspended* degree, i.e. c = −r.
At degree c we must kill exactly d(Q^{c−1}), not all of Q^c.
Below it all homogeneous components are killed. Checked for a
noncommutative algebra, with no assumption of commutativity on Q.
-/

namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)


def low : Submodule k Q := ⨆ i : ℤ, ⨆ _ : i < c, P.weight i

noncomputable def edge : Submodule k Q := (P.weight (c-1)).map P.dQ

noncomputable def discard : Submodule k Q := P.low c ⊔ P.edge c

theorem low_le {L : Submodule k Q} (h : ∀ i, i < c → P.weight i ≤ L) : P.low c ≤ L :=
  iSup_le fun i => iSup_le (h i)

theorem mem_low {i : ℤ} {x : Q} (hx : x ∈ P.weight i) (lt : i < c) : x ∈ P.low c :=
  (le_iSup_of_le i (le_iSup_of_le lt le_rfl) : P.weight i ≤ P.low c) hx

theorem drop_low {i : ℤ} {x : Q} (hx : x ∈ P.weight i) (lt : i < c) : x ∈ P.discard c :=
  (le_sup_left : P.low c ≤ P.discard c) (P.mem_low c hx lt)

theorem drop_edge {x : Q} (hx : x ∈ P.weight (c-1)) : P.dQ x ∈ P.discard c :=
  (le_sup_right : P.edge c ≤ P.discard c) ⟨x,hx,rfl⟩

theorem edge_weight : P.edge c ≤ P.weight c := by
  rintro _ ⟨x,hx,rfl⟩
  simpa only [Int.sub_add_cancel] using P.dQ_grade hx

theorem discard_le {L : Submodule k Q} (lo : ∀ i, i < c → P.weight i ≤ L)
    (ed : ∀ x ∈ P.weight (c-1), P.dQ x ∈ L) : P.discard c ≤ L := by
  refine sup_le (P.low_le c lo) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ed x hx

theorem discard_d : P.discard c ≤ (P.discard c).comap P.dQ := by
  apply P.discard_le c
  · intro i lt y hy
    by_cases e : i = c-1
    · subst i
      exact P.drop_edge c hy
    exact P.drop_low c (P.dQ_grade hy) (by omega)
  · intro x _
    rw [Submodule.mem_comap,P.dQ_sq]
    exact Submodule.zero_mem _

theorem discard_mul_hom {i : ℤ} {x : Q} (hx : x ∈ P.weight i) (hi : i ≤ 0) :
    P.discard c ≤ (P.discard c).comap (LinearMap.mul k Q x) := by
  apply P.discard_le c
  · intro j lt y hy
    exact P.drop_low c (P.mul_grade hx hy) (by omega)
  · intro y hy
    change x * P.dQ y ∈ P.discard c
    by_cases z : i = 0
    · subst i
      have e : P.dQ (x*y) = x * P.dQ y := by
        rw [P.dQ_leibniz hx, P.degreeZero_cycle ⟨x,hx⟩,sign_zero,one_smul,zero_mul,zero_add]
      rw [← e]
      exact P.drop_edge c (by simpa only [zero_add] using P.mul_grade hx hy)
    · exact P.drop_low c (P.mul_grade hx (P.dQ_grade hy)) (by omega)

theorem discard_mul_hom_right {i : ℤ} {x : Q} (hx : x ∈ P.weight i) (hi : i ≤ 0) :
    P.discard c ≤ (P.discard c).comap ((LinearMap.mul k Q).flip x) := by
  apply P.discard_le c
  · intro j lt y hy
    exact P.drop_low c (P.mul_grade hy hx) (by omega)
  · intro y hy
    change P.dQ y * x ∈ P.discard c
    by_cases z : i = 0
    · subst i
      have e : P.dQ (y*x) = P.dQ y * x := by
        rw [P.dQ_leibniz hy,P.degreeZero_cycle ⟨x,hx⟩,mul_zero,smul_zero,add_zero]
      rw [← e]
      exact P.drop_edge c (by simpa only [add_zero] using P.mul_grade hy hx)
    · exact P.drop_low c (P.mul_grade (P.dQ_grade hy) hx) (by omega)

theorem all_weights {L : Submodule k Q} (h : ∀ i, i ≤ 0 → P.weight i ≤ L) (x : Q) :
    x ∈ L := by
  have e : ⨆ i, P.weight i ≤ L := by
    apply iSup_le
    intro i
    rcases le_or_gt i 0 with hi|hi
    · exact h i hi
    · rw [P.nonpositive hi]
      exact bot_le
  rw [P.weight_spans] at e
  exact e trivial

theorem discard_mul (x : Q) {y : Q} (hy : y ∈ P.discard c) : x*y ∈ P.discard c := by
  apply P.all_weights (L:=(P.discard c).comap ((LinearMap.mul k Q).flip y)) _ x
  intro i hi z hz
  exact P.discard_mul_hom c hz hi hy

theorem discard_mul_right (x : Q) {y : Q} (hy : y ∈ P.discard c) : y*x ∈ P.discard c := by
  apply P.all_weights (L:=(P.discard c).comap (LinearMap.mul k Q y)) _ x
  intro i hi z hz
  exact P.discard_mul_hom_right c hz hi hy

noncomputable def cutIdeal : Ideal Q where
  carrier := P.discard c
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := fun x _ hy => P.discard_mul c x hy

instance cutIdeal_two_sided : (P.cutIdeal c).IsTwoSided where
  mul_mem_of_left := by
    intro y x hy
    exact P.discard_mul_right c x hy

theorem project_hit {i : ℤ} {x : Q} (hx : x ∈ P.weight i) : P.project i x = x := by
  have h : P.weight i ≤ LinearMap.ker (P.project i - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro x ⟨a,ha,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,
      project_atom,if_pos ha,sub_self]
  exact sub_eq_zero.mp (show P.project i x - x = 0 from h hx)

theorem project_miss {i j : ℤ} {x : Q} (ne : j ≠ i) (hx : x ∈ P.weight j) :
    P.project i x = 0 := by
  have h : P.weight j ≤ LinearMap.ker (P.project i) := by
    apply Submodule.span_le.mpr
    rintro x ⟨a,ha,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,project_atom,if_neg (by omega)]
  exact h hx

theorem project_discard (i : ℤ) : P.discard c ≤ (P.discard c).comap (P.project i) := by
  apply P.discard_le c
  · intro j lt x hx
    rw [Submodule.mem_comap]
    by_cases e : j = i
    · subst j
      rw [P.project_hit hx]
      exact P.drop_low c hx lt
    · rw [P.project_miss e hx]
      exact Submodule.zero_mem _
  · intro x hx
    rw [Submodule.mem_comap]
    have h : P.dQ x ∈ P.weight c := P.edge_weight c ⟨x,hx,rfl⟩
    by_cases e : c = i
    · subst i
      rw [P.project_hit h]
      exact P.drop_edge c hx
    · rw [P.project_miss e h]
      exact Submodule.zero_mem _

theorem discard_above {i : ℤ} {x : Q} (gt : c < i) (hx : x ∈ P.weight i) :
    x ∈ P.discard c ↔ x = 0 := by
  constructor
  · intro h
    have e : P.discard c ≤ LinearMap.ker (P.project i) := by
      apply P.discard_le c
      · intro j lt y hy
        exact P.project_miss (by omega : j ≠ i) hy
      · intro y hy
        exact P.project_miss (by omega : c ≠ i) (P.edge_weight c ⟨y,hy,rfl⟩)
    exact (P.project_hit hx).symm.trans (e h)
  · rintro rfl
    exact Submodule.zero_mem _

theorem discard_at {x : Q} (hx : x ∈ P.weight c) :
    x ∈ P.discard c ↔ ∃ y ∈ P.weight (c-1), P.dQ y = x := by
  constructor
  · intro h
    have e : P.discard c ≤ (P.edge c).comap (P.project c) := by
      apply P.discard_le c
      · intro j lt y hy
        rw [Submodule.mem_comap,P.project_miss lt.ne hy]
        exact Submodule.zero_mem _
      · intro y hy
        rw [Submodule.mem_comap,P.project_hit (P.edge_weight c ⟨y,hy,rfl⟩)]
        exact ⟨y,hy,rfl⟩
    have z : P.project c x ∈ P.edge c := e h
    rw [P.project_hit hx] at z
    exact z
  · rintro ⟨y,hy,rfl⟩
    exact P.drop_edge c hy

#print axioms discard_d
#print axioms cutIdeal_two_sided
#print axioms discard_above
#print axioms discard_at
end HigherReconstruction.HHBarMap.DGSide

