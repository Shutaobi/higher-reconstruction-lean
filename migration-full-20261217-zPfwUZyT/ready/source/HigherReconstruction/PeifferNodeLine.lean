import HigherReconstruction.PeifferNodeCharts

/-! # The pushforward line as a module over the polynomial cone
In the first trivialization the distinguished generators are 1 and T.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]

def line : Submodule (cone k) (Laurent k) where
  carrier := { x | (x : Weight →₀ k) ∈ Common k 1 }
  zero_mem' := (Common k 1).zero_mem
  add_mem' hx hy := (Common k 1).add_mem hx hy
  smul_mem' r _ hx := closed k ((cone_section k _).mp r.property) hx

scoped instance lineMod : Module (cone k) (line k) := Submodule.module _
scoped instance lineScalar : SMul (cone k) (line k) := (lineMod k).toSMul

def lineA : line k := ⟨1,Finsupp.single_mem_supported k 1 (a:=0) (by
  change (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 2*0+1
  decide)⟩

def lineB : line k := ⟨T k,Finsupp.single_mem_supported k 1 (a:=(0,0,1)) (by
  change (0:ℤ) ≤ 1 ∧ (1:ℤ) ≤ 2*0+1
  decide)⟩

def cU : cone k := ⟨U k,cone_mon k (0,1,0) (by
  change (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 2*1+0
  decide)⟩
def cV : cone k := ⟨V k,cone_mon k (0,1,2) (by
  change (0:ℤ) ≤ 2 ∧ (2:ℤ) ≤ 2*1+0
  decide)⟩
def cW : cone k := ⟨W k,cone_mon k (0,1,1) (by
  change (0:ℤ) ≤ 1 ∧ (1:ℤ) ≤ 2*1+0
  decide)⟩

theorem first_rel : cW k • lineA k = cU k • lineB k := by
  apply Subtype.ext
  change W k * 1 = U k * T k
  rw [mul_one,UT]

theorem second_rel : cV k • lineA k = cW k • lineB k := by
  apply Subtype.ext
  change V k * 1 = W k * T k
  rw [mul_one,WT]

theorem line_span (x : line k) :
    ∃ a b : cone k, a • lineA k + b • lineB k = x := by
  have h : (x.val : Weight →₀ k) ∈ Common k 1 := x.property
  rw [generated_line] at h
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,e⟩ := Submodule.mem_sup.mp h
  refine ⟨⟨a,(cone_section k a).mpr ha⟩,⟨b,(cone_section k b).mpr hb⟩,Subtype.ext ?_⟩
  let A : Laurent k := a
  let B : Laurent k := b
  change A * 1 + B * T k = x.val
  rw [mul_one,mul_comm _ (T k)]
  exact e

#print axioms line_span
end HigherReconstruction.ResidueDual.Node.Cech

