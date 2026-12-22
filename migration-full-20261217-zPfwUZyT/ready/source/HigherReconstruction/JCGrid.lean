import HigherReconstruction.JCDense

/-!
# Tests on the simultaneous jet chart

The chosen test space is literally the continuous dual: functionals
annihilating some open kernel. Finite-dimensionality is used only to
recover any given jet from finitely many coordinates.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint
namespace ChartTest

variable {A : Type u} [AddCommGroup A] [Module k A]
  {J : ℕ → Type u} [∀ n, AddCommGroup (J n)] [∀ n, Module k (J n)]

variable (C : Chart k A J)

def probes : Submodule k (Dual k A) where
  carrier := {l | ∃ n, C.basis.atLevel n ≤ LinearMap.ker l}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro l m ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨max i j,?_⟩
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.add_apply,
      LinearMap.mem_ker.mp (hi (C.basis.anti (le_max_left _ _) hx)),
      LinearMap.mem_ker.mp (hj (C.basis.anti (le_max_right _ _) hx)),add_zero]
  smul_mem' := by
    rintro r l ⟨i,hi⟩
    refine ⟨i,?_⟩
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.smul_apply,LinearMap.mem_ker.mp (hi hx),smul_zero]

theorem probe_iff (l : Dual k A) :
    l∈probes C ↔ @Continuous _ _ C.basis.topology ⊥ l := by
  constructor
  · rintro ⟨n,hn⟩
    rw [continuous_def]
    intro U _ x hx
    refine ⟨n,?_⟩
    intro y hy
    have he := LinearMap.mem_ker.mp (hn hy)
    rw [map_sub,sub_eq_zero] at he
    change l y∈U
    rw [he]
    exact hx
  · intro hl
    letI := C.basis.topology
    letI : TopologicalSpace k := ⊥
    letI : DiscreteTopology k := discreteTopology_bot _
    have ho := (isOpen_discrete ({0} : Set k)).preimage hl
    obtain ⟨n,hn⟩ := ho 0 (map_zero l)
    exact ⟨n,fun y hy => hn y (by rwa [sub_zero])⟩

def fromJet (n : ℕ) : Dual k (J n) →ₗ[k] probes C :=
  (transpose (C.cut n)).codRestrict _ (fun _ =>
    ⟨n,fun x hx => by
      rw [LinearMap.mem_ker,transpose_apply,LinearMap.mem_ker.mp hx,map_zero]⟩)

theorem factor (l : probes C) : ∃ n, ∃ f : Dual k (J n), fromJet C n f = l := by
  obtain ⟨n,hn⟩ := l.property
  have h (x y : A) (e : C.cut n x=C.cut n y) : l.val x = l.val y := by
    have hu := hn (show x-y∈C.basis.atLevel n from
      LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self]))
    rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at hu
  obtain ⟨g,hg⟩ := through _ _ (C.onto n) h
  exact ⟨n,g,Subtype.ext hg⟩

theorem tests [∀ n, FiniteDimensional k (J n)] :
    Tests C.cut (ev (probes C)) where
  onto := C.onto
  lower := by
    intro i j hij a b he
    have hm : a-b ∈ LinearMap.ker (C.cut i) := C.basis.anti hij
      (LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self]))
    rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at hm
  dense := dense _
  read := by
    intro l
    obtain ⟨n,g,rfl⟩ := factor C l
    exact ⟨n,fun a b he => congrArg g he⟩
  see := by
    intro n
    let b := Module.Free.chooseBasis k (J n)
    letI := Module.Finite.finite_basis b
    letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex k (J n))
    refine ⟨Finset.univ.image (fun i => fromJet C n (b.coord i)),?_⟩
    intro a a' e
    apply b.ext_elem_iff.mpr
    intro i
    exact e _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

#print axioms tests
#print axioms probe_iff
end ChartTest
end Joint
end HigherReconstruction.PCDual
