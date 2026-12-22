import HigherReconstruction.HHCOSTauPath

/-!
# Basis-free good cut ideal for arbitrary intermediate dg algebras

Generalization of HHBarCutIdeal: no coordinate presentation,
no augmentation, and no distinguished basis for the unit are needed.
This matters even in the acyclic case.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] {X Y Z : AlgebraDG k}


structure Negative (k : Type u) [Field k] where
  D : AlgebraDG k
  nonpos : D.Nonpositive

namespace Negative
variable (P : Negative k) (c : ℤ)


theorem zero_cycle {x : P.D.T} (hx : x ∈ P.D.W 0) : P.D.d x = 0 := by
  have h := P.D.valid.shift hx
  rwa [P.nonpos _ (by decide),Submodule.mem_bot] at h

def low : Submodule k P.D.T := ⨆ i : ℤ, ⨆ _ : i < c, P.D.W i

def edge : Submodule k P.D.T := (P.D.W (c-1)).map P.D.d

def discard : Submodule k P.D.T := P.low c ⊔ P.edge c

theorem low_le {L : Submodule k P.D.T} (h : ∀ i, i < c → P.D.W i ≤ L) : P.low c ≤ L :=
  iSup_le fun i => iSup_le (h i)

theorem mem_low {i : ℤ} {x : P.D.T} (hx : x ∈ P.D.W i) (lt : i < c) : x ∈ P.low c :=
  (le_iSup_of_le i (le_iSup_of_le lt le_rfl) : P.D.W i ≤ P.low c) hx

theorem drop_low {i : ℤ} {x : P.D.T} (hx : x ∈ P.D.W i) (lt : i < c) : x ∈ P.discard c :=
  (le_sup_left : P.low c ≤ P.discard c) (P.mem_low c hx lt)

theorem drop_edge {x : P.D.T} (hx : x ∈ P.D.W (c-1)) : P.D.d x ∈ P.discard c :=
  (le_sup_right : P.edge c ≤ P.discard c) ⟨x,hx,rfl⟩

theorem edge_weight : P.edge c ≤ P.D.W c := by
  rintro _ ⟨x,hx,rfl⟩
  simpa only [Int.sub_add_cancel] using P.D.valid.shift hx

theorem discard_le {L : Submodule k P.D.T} (lo : ∀ i, i < c → P.D.W i ≤ L)
    (ed : ∀ x ∈ P.D.W (c-1), P.D.d x ∈ L) : P.discard c ≤ L := by
  refine sup_le (P.low_le c lo) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ed x hx

theorem discard_d : P.discard c ≤ (P.discard c).comap P.D.d := by
  apply P.discard_le c
  · intro i lt y hy
    by_cases e : i = c-1
    · subst i
      exact P.drop_edge c hy
    exact P.drop_low c (P.D.valid.shift hy) (by omega)
  · intro x _
    rw [Submodule.mem_comap,P.D.valid.square]
    exact Submodule.zero_mem _

theorem discard_mul_hom {i : ℤ} {x : P.D.T} (hx : x ∈ P.D.W i) (hi : i ≤ 0) :
    P.discard c ≤ (P.discard c).comap (LinearMap.mul k P.D.T x) := by
  apply P.discard_le c
  · intro j lt y hy
    exact P.drop_low c (P.D.valid.product hx hy) (by omega)
  · intro y hy
    change x * P.D.d y ∈ P.discard c
    by_cases z : i = 0
    · subst i
      have e : P.D.d (x*y) = x * P.D.d y := by
        rw [P.D.valid.leibniz hx, P.zero_cycle hx,sign_zero,one_smul,zero_mul,zero_add]
      rw [← e]
      exact P.drop_edge c (by simpa only [zero_add] using P.D.valid.product hx hy)
    · exact P.drop_low c (P.D.valid.product hx (P.D.valid.shift hy)) (by omega)

theorem discard_mul_hom_right {i : ℤ} {x : P.D.T} (hx : x ∈ P.D.W i) (hi : i ≤ 0) :
    P.discard c ≤ (P.discard c).comap ((LinearMap.mul k P.D.T).flip x) := by
  apply P.discard_le c
  · intro j lt y hy
    exact P.drop_low c (P.D.valid.product hy hx) (by omega)
  · intro y hy
    change P.D.d y * x ∈ P.discard c
    by_cases z : i = 0
    · subst i
      have e : P.D.d (y*x) = P.D.d y * x := by
        rw [P.D.valid.leibniz hy,P.zero_cycle hx,mul_zero,smul_zero,add_zero]
      rw [← e]
      exact P.drop_edge c (by simpa only [add_zero] using P.D.valid.product hy hx)
    · exact P.drop_low c (P.D.valid.product (P.D.valid.shift hy) hx) (by omega)

theorem all_weights {L : Submodule k P.D.T} (h : ∀ i, i ≤ 0 → P.D.W i ≤ L) (x : P.D.T) :
    x ∈ L := by
  have e : ⨆ i, P.D.W i ≤ L := by
    apply iSup_le
    intro i
    rcases le_or_gt i 0 with hi|hi
    · exact h i hi
    · rw [P.nonpos _ hi]
      exact bot_le
  rw [P.D.valid.grading.submodule_iSup_eq_top] at e
  exact e trivial

theorem discard_mul (x : P.D.T) {y : P.D.T} (hy : y ∈ P.discard c) : x*y ∈ P.discard c := by
  apply P.all_weights (L:=(P.discard c).comap ((LinearMap.mul k P.D.T).flip y)) _ x
  intro i hi z hz
  exact P.discard_mul_hom c hz hi hy

theorem discard_mul_right (x : P.D.T) {y : P.D.T} (hy : y ∈ P.discard c) : y*x ∈ P.discard c := by
  apply P.all_weights (L:=(P.discard c).comap (LinearMap.mul k P.D.T y)) _ x
  intro i hi z hz
  exact P.discard_mul_hom_right c hz hi hy

def cutIdeal : Ideal P.D.T where
  carrier := P.discard c
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := fun x _ hy => P.discard_mul c x hy

instance cutIdeal_two_sided : (P.cutIdeal c).IsTwoSided where
  mul_mem_of_left := by
    intro y x hy
    exact P.discard_mul_right c x hy

theorem project_discard (i : ℤ) : P.discard c ≤ (P.discard c).comap (P.D.projection i) := by
  apply P.discard_le c
  · intro j lt x hx
    rw [Submodule.mem_comap]
    by_cases e : j = i
    · subst j
      rw [P.D.hit hx]
      exact P.drop_low c hx lt
    · rw [P.D.miss e hx]
      exact Submodule.zero_mem _
  · intro x hx
    rw [Submodule.mem_comap]
    have h : P.D.d x ∈ P.D.W c := P.edge_weight c ⟨x,hx,rfl⟩
    by_cases e : c = i
    · subst i
      rw [P.D.hit h]
      exact P.drop_edge c hx
    · rw [P.D.miss e h]
      exact Submodule.zero_mem _

theorem discard_above {i : ℤ} {x : P.D.T} (gt : c < i) (hx : x ∈ P.D.W i) :
    x ∈ P.discard c ↔ x = 0 := by
  constructor
  · intro h
    have e : P.discard c ≤ LinearMap.ker (P.D.projection i) := by
      apply P.discard_le c
      · intro j lt y hy
        exact P.D.miss (by omega : j ≠ i) hy
      · intro y hy
        exact P.D.miss (by omega : c ≠ i) (P.edge_weight c ⟨y,hy,rfl⟩)
    exact (P.D.hit hx).symm.trans (e h)
  · rintro rfl
    exact Submodule.zero_mem _

theorem discard_at {x : P.D.T} (hx : x ∈ P.D.W c) :
    x ∈ P.discard c ↔ ∃ y ∈ P.D.W (c-1), P.D.d y = x := by
  constructor
  · intro h
    have e : P.discard c ≤ (P.edge c).comap (P.D.projection c) := by
      apply P.discard_le c
      · intro j lt y hy
        rw [Submodule.mem_comap,P.D.miss lt.ne hy]
        exact Submodule.zero_mem _
      · intro y hy
        rw [Submodule.mem_comap,P.D.hit (P.edge_weight c ⟨y,hy,rfl⟩)]
        exact ⟨y,hy,rfl⟩
    have z : P.D.projection c x ∈ P.edge c := e h
    rw [P.D.hit hx] at z
    exact z
  · rintro ⟨y,hy,rfl⟩
    exact P.drop_edge c hy

end Negative

end HigherReconstruction.HHPrimitive.COS
