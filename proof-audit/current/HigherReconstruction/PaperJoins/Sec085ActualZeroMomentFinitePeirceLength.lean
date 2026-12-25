import HigherReconstruction.PaperJoins.Sec085ActualZeroMomentLengthCoaction

/-! The length pieces of the actual zero-moment presentation are an internal
direct sum, including every Peirce block. The finite bound comes from the
proved Length.bounded, not from MOV. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open scoped BigOperators
open HigherReconstruction.D5Contact.Formal.Geometry.Moment
universe u
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
variable {D : Diagram (0 : Weyl.Vec K) B} (p : Presented D)

def exactLengthSpan85 (D : Diagram (0 : Weyl.Vec K) B) (n : ℕ) : Submodule K B :=
  Submodule.span K (⋃ i : V, path D i '' {w : List Edge | w.length = n})

theorem zeroMomentCoefficientMemExactSpan85 (n : ℕ) (x : B) :
    zeroMomentCoefficient85 p n x ∈ exactLengthSpan85 D n := by
  have hx : x ∈ layer D 11 := by rw [bounded p]; trivial
  refine Submodule.span_induction (p:=fun y _ =>
    zeroMomentCoefficient85 p n y ∈ exactLengthSpan85 D n) ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨i,w,_,rfl⟩ := Set.mem_iUnion.mp hy
    rw [zeroMomentCoefficientPath85]
    by_cases h : w.length = n
    · rw [if_pos h]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,w,h,rfl⟩)
    · rw [if_neg h]
      exact (exactLengthSpan85 D n).zero_mem
  · change zeroMomentCoefficient85 p n 0 ∈ exactLengthSpan85 D n
    rw [map_zero]
    exact (exactLengthSpan85 D n).zero_mem
  · intro y z _ _ hy hz
    rw [map_add]
    exact (exactLengthSpan85 D n).add_mem hy hz
  · intro c y _ hy
    rw [map_smul]
    exact (exactLengthSpan85 D n).smul_mem c hy

theorem zeroMomentCoefficientOnExactSpan85 (n m : ℕ) (x : B)
    (hx : x ∈ exactLengthSpan85 D m) :
    zeroMomentCoefficient85 p n x = if m=n then x else 0 := by
  by_cases h : m=n
  · subst m
    simp
    refine Submodule.span_induction (p:=fun y _ => zeroMomentCoefficient85 p n y=y)
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hy
      have hlen : w.length = n := hw
      rw [zeroMomentCoefficientPath85,if_pos hlen]
    · exact map_zero _
    · intro y z _ _ hy hz
      rw [map_add,hy,hz]
    · intro c y _ hy
      rw [map_smul,hy]
  · simp only [if_neg h]
    refine Submodule.span_induction (p:=fun y _ => zeroMomentCoefficient85 p n y=0)
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hy
      rw [zeroMomentCoefficientPath85,if_neg (fun z => h (hw.symm.trans z))]
    · exact map_zero _
    · intro y z _ _ hy hz
      rw [map_add,hy,hz,add_zero]
    · intro c y _ hy
      rw [map_smul,hy,smul_zero]

theorem zeroMomentCoefficientSum85 (x : B) :
    ∑ n : Fin 12, zeroMomentCoefficient85 p n.val x = x := by
  have hx : x ∈ layer D 11 := by rw [bounded p]; trivial
  refine Submodule.span_induction
    (p:=fun y _ => ∑ n : Fin 12, zeroMomentCoefficient85 p n.val y = y)
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hy
    let m : Fin 12 := ⟨w.length, Nat.lt_succ_of_le hw⟩
    rw [Finset.sum_eq_single m]
    · rw [zeroMomentCoefficientPath85, if_pos rfl]
    · intro n _ hn
      rw [zeroMomentCoefficientPath85, if_neg (fun h => hn (Fin.ext h.symm))]
    · intro h
      exact False.elim (h (Finset.mem_univ m))
  · simp only [map_zero,Finset.sum_const_zero]
  · intro y z _ _ hy hz
    simp only [map_add,Finset.sum_add_distrib,hy,hz]
  · intro c y _ hy
    simp only [map_smul,←Finset.smul_sum,hy]

def zeroMomentPeirceLengthPieces85 (D : Diagram (0 : Weyl.Vec K) B)
    (i j : V) (n : Fin 12) : Submodule K B := MOV.block D i j ⊓ exactLengthSpan85 D n.val

theorem zeroMomentPeirceCoefficientMem85 (i j : V) (n : Fin 12) (x : MOV.block D i j) :
    zeroMomentCoefficient85 p n.val x.val ∈ zeroMomentPeirceLengthPieces85 D i j n := by
  have hx := (MOV.block_iff D i j x.val).mp x.property
  refine ⟨(MOV.block_iff D i j _).mpr ⟨?_,?_⟩,zeroMomentCoefficientMemExactSpan85 p _ _⟩
  · rw [← zeroMomentCoefficientVertexLeft85 p,hx.1]
  · rw [← zeroMomentCoefficientVertexRight85 p,hx.2]

def zeroMomentPeirceLengthEquiv85 (i j : V) :
    (∀ n : Fin 12, zeroMomentPeirceLengthPieces85 D i j n) ≃ₗ[K] MOV.block D i j where
  toFun x := ⟨∑ n, (x n).val, (MOV.block D i j).sum_mem (fun n _ => (x n).property.1)⟩
  invFun x n := ⟨zeroMomentCoefficient85 p n.val x.val, zeroMomentPeirceCoefficientMem85 p i j n x⟩
  left_inv x := by
    funext n
    apply Subtype.ext
    change zeroMomentCoefficient85 p n.val (∑ q : Fin 12, (x q).val) = (x n).val
    rw [map_sum,Finset.sum_eq_single n]
    · rw [zeroMomentCoefficientOnExactSpan85 p n.val n.val _ (x n).property.2,if_pos rfl]
    · intro q _ hne
      rw [zeroMomentCoefficientOnExactSpan85 p n.val q.val _ (x q).property.2,
        if_neg (fun h => hne (Fin.ext h))]
    · intro h
      exact False.elim (h (Finset.mem_univ n))
  right_inv x := by
    apply Subtype.ext
    exact zeroMomentCoefficientSum85 p x.val
  map_add' x y := by
    apply Subtype.ext
    change ∑ n, ((x n).val + (y n).val) = (∑ n, (x n).val) + ∑ n, (y n).val
    rw [Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    change ∑ n, c • (x n).val = c • ∑ n, (x n).val
    rw [Finset.smul_sum]

theorem zeroMomentPeirceLengthRead85 (i j : V)
    (x : ∀ n : Fin 12, zeroMomentPeirceLengthPieces85 D i j n) :
    ((zeroMomentPeirceLengthEquiv85 p i j) x).val = ∑ n, (x n).val := rfl

#print axioms zeroMomentCoefficientMemExactSpan85
#print axioms zeroMomentCoefficientOnExactSpan85
#print axioms zeroMomentCoefficientSum85
#print axioms zeroMomentPeirceLengthEquiv85
#print axioms zeroMomentPeirceLengthRead85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
end
