import HigherReconstruction.LBPort

/-! The raw (possibly very large) dg algebra on a live vertex has a
homogeneous Hamel basis containing its actual unit. No boundedness
or local finite-dimensionality of the cochains is assumed. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

structure Coordinates (X : Live k) where
  I : Type u
  b : Module.Basis I k X.val.T
  deg : I → ℤ
  u : I
  un : b u = 1
  degree_unit : deg u = 0
  wt : ∀ i, b i ∈ X.val.W (deg i)
  coeff : ∀ n x, x ∈ X.val.W n → ∀ i ∈ (b.repr x).support, deg i = n

theorem one_ne (X : Live k) : (1:X.val.T) ≠ 0 := by
  intro h
  have eq (z : Cy X 0) : z = 0 := by
    apply Subtype.ext
    change z.val = 0
    exact (one_mul z.val).symm.trans ((congrArg (· * z.val) h).trans (zero_mul z.val))
  have zero (x : COS.H X.val 0) : x = 0 := by
    obtain ⟨z,rfl⟩ := (At.boundaries X.val.W X.val.d 0).mkQ_surjective x
    rw [eq z,map_zero]
  obtain ⟨x,y,ne⟩ := X.property
  exact ne ((zero x).trans (zero y).symm)

theorem include_one (X : Live k) (n : ℤ) :
    ∃ (I : Type u) (b : Module.Basis I k (X.val.W n)),
      n = 0 → ∃ i, (b i).val = 1 := by
  by_cases h : n = 0
  · subst n
    let x : X.val.W 0 := ⟨1,X.val.valid.unit⟩
    have hx : x ≠ 0 := fun h => one_ne X (congrArg Subtype.val h)
    let a : LinearIndepOn k id {x} := LinearIndepOn.singleton k hx
    refine ⟨_,Module.Basis.extend a,fun _ => ⟨⟨x,Module.Basis.subset_extend a (Set.mem_singleton x)⟩,?_⟩⟩
    exact congrArg Subtype.val (Module.Basis.extend_apply_self _ _)
  · exact ⟨_,Module.Free.chooseBasis k (X.val.W n),fun hn => (h hn).elim⟩

theorem coordinates_exist (X : Live k) : Nonempty (Coordinates X) := by
  choose I b hu using include_one X
  obtain ⟨i,hi⟩ := hu 0 rfl
  let G := X.val.valid.grading
  refine ⟨⟨Sigma I,G.collectedBasis b,Sigma.fst,⟨0,i⟩,?_,rfl,G.collectedBasis_mem b,?_⟩⟩
  · rw [G.collectedBasis_coe]
    exact hi
  · intro n x hx a ha
    by_contra neq
    exact Finsupp.mem_support_iff.mp ha (G.collectedBasis_repr_of_mem_ne b (Ne.symm neq) hx)

#print axioms Coordinates
#print axioms one_ne
#print axioms include_one
#print axioms coordinates_exist
end HigherReconstruction.HHPrimitive.Anchor.Local
end
