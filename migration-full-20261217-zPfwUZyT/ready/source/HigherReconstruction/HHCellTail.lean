import HigherReconstruction.HHBarNormalGrading

/-!
# §4: lower canonical truncation of an arbitrary right dg module

Here j denotes the *first retained cohomological degree*. We kill
weights < j and their differentials, not the entire weight j. The
right-Q stability argument uses nonpositivity of Q and the Leibniz
rule. We need separation only on homogeneous elements.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

def Separated (V : Target P X) : Prop :=
  ∀ i, ∃ e : X →ₗ[k] X, (∀ x ∈ V.weight i, e x = x) ∧
    ∀ l, l ≠ i → ∀ x ∈ V.weight l, e x = 0

def ExactFrom (V : Target P X) (j : ℤ) : Prop :=
  ∀ i, j ≤ i → ∀ x ∈ V.weight i, V.δ x = 0 → ∃ y ∈ V.weight (i-1), V.δ y = x

theorem sep_normal (P : DGSide M Q) (U : RightAct k R S) :
    Separated (normalTarget P U) :=
  fun i => ⟨Normal.project P i,Normal.proj_hit P i,Normal.proj_miss P i⟩

variable (V : Target P X) (j : ℤ)

def tail : Submodule k X := ⨆ i : ℤ, ⨆ (_ : i < j), V.weight i

def small : Submodule k X := tail V j ⊔ (tail V j).map V.δ

theorem tail_in {i : ℤ} (hi : i < j) : V.weight i ≤ tail V j :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem tail_le {L : Submodule k X} (h : ∀ i : ℤ, i < j → V.weight i ≤ L) :
    tail V j ≤ L := iSup_le fun i => iSup_le (h i)

theorem small_in {i : ℤ} (hi : i < j) : V.weight i ≤ small V j :=
  le_trans (tail_in V j hi) le_sup_left

theorem small_d : small V j ≤ (small V j).comap V.δ := by
  apply sup_le
  · intro x hx
    exact (le_sup_right : (tail V j).map V.δ ≤ small V j) ⟨x,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [Submodule.mem_comap,V.square]
    exact Submodule.zero_mem _

theorem tail_act (q : Q) : tail V j ≤ (tail V j).comap (V.action.act q) := by
  apply tail_le
  intro i hi x hx
  have h : (⨆ l : ℤ, P.weight l) ≤
      (tail V j).comap (V.action.act.flip x) := by
    apply iSup_le
    intro l y hy
    by_cases hl : 0 < l
    · rw [P.nonpositive hl, Submodule.mem_bot] at hy
      rw [hy]
      exact Submodule.zero_mem _
    · exact (tail_in V j (i:=i+l) (by omega)) (V.act_weight hx hy)
  rw [P.weight_spans] at h
  exact h (Submodule.mem_top (x:=q))

theorem small_act (q : Q) : small V j ≤ (small V j).comap (V.action.act q) := by
  have first (z : Q) {x : X} (hx : x ∈ tail V j) : V.action.act z x ∈ small V j :=
    (le_sup_left : tail V j ≤ small V j) (tail_act V j z hx)
  apply sup_le
  · exact fun _ hx => first q hx
  · rw [Submodule.map_le_iff_le_comap]
    apply tail_le
    intro i hi x hx
    change V.action.act q (V.δ x) ∈ small V j
    have h := tail_in V j hi hx
    have e : V.δ (V.action.act q x) ∈ small V j := small_d V j (first q h)
    rw [V.leibniz i x hx] at e
    exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ (first (P.dQ q) h))).mp e

theorem small_disjoint (sep : Separated V) {i : ℤ} (hi : j < i)
    {x : X} (hx : x ∈ V.weight i) (hs : x ∈ small V j) : x = 0 := by
  obtain ⟨e,hit,miss⟩ := sep i
  have h : small V j ≤ LinearMap.ker e := by
    apply sup_le
    · apply tail_le
      intro l hl z hz
      exact miss l (by omega) z hz
    · rw [Submodule.map_le_iff_le_comap]
      apply tail_le
      intro l hl z hz
      exact miss (l+1) (by omega) _ (V.δ_grade _ _ hz)
  exact (hit x hx).symm.trans (h hs)

end
end HigherReconstruction.HHCells
