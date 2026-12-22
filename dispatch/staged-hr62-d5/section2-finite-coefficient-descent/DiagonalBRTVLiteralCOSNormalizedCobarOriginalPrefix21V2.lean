import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordGrade21

/-! The original ordered clean product has a literal flattened
letter word. At a genuine internal block split, the prefix and the
degree before the cut agree with that flattened original word. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {J : ℤ → Type} (u : Sigma J)

def normalizedCobFlatten21 (xs : List (CleanBlock21 u)) : List (Sigma J) :=
  (xs.map fun b => b.val.val).flatten

theorem normalizedCobFlatten_single21 (b : CleanBlock21 u) :
    normalizedCobFlatten21 u [b] = b.val.val := by
  change b.val.val ++ [] = b.val.val
  exact List.append_nil _

theorem normalizedCobFlatten_append21 (xs ys : List (CleanBlock21 u)) :
    normalizedCobFlatten21 u (xs++ys) = normalizedCobFlatten21 u xs ++ normalizedCobFlatten21 u ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change b.val.val ++ normalizedCobFlatten21 u (xs++ys) =
      (b.val.val ++ normalizedCobFlatten21 u xs) ++ normalizedCobFlatten21 u ys
    rw [ih,List.append_assoc]

theorem normalizedCobFlatten_length21 (xs : List (CleanBlock21 u)) :
    (normalizedCobFlatten21 u xs).length = (xs.map fun b => b.val.val.length).sum := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (b.val.val ++ normalizedCobFlatten21 u xs).length =
      (b.val.val.length :: xs.map (fun c => c.val.val.length)).sum
    rw [List.length_append,ih,List.sum_cons]

theorem normalizedCobCleanBlock_length_pos21 (b : CleanBlock21 u) : 0 < b.val.val.length :=
  List.length_pos_iff.mpr b.val.property

private theorem take_length_left21 {A : Type} (v w : List A) :
    (v++w).take v.length = v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change a :: (v++w).take v.length = a :: v
    rw [ih]

theorem normalizedCobFlatten_atRefinement21 (L R : List (CleanBlock21 u)) (b : CleanBlock21 u)
    (v z : List (Sigma J)) (hb : b.val.val = v++z) :
    normalizedCobFlatten21 u (L++[b]++R) =
      (normalizedCobFlatten21 u L++v) ++ (z++normalizedCobFlatten21 u R) := by
  simp only [normalizedCobFlatten_append21,normalizedCobFlatten_single21,hb,List.append_assoc]

theorem normalizedCobFlatten_takeAtRefinement21 (L R : List (CleanBlock21 u)) (b : CleanBlock21 u)
    (v z : List (Sigma J)) (hb : b.val.val = v++z) :
    (normalizedCobFlatten21 u (L++[b]++R)).take ((normalizedCobFlatten21 u L).length+v.length) =
      normalizedCobFlatten21 u L++v := by
  rw [normalizedCobFlatten_atRefinement21 u L R b v z hb,← List.length_append]
  exact take_length_left21 _ _

theorem normalizedCobFlatten_interiorAtRefinement21 (L R : List (CleanBlock21 u)) (b : CleanBlock21 u)
    (v z : List (Sigma J)) (hb : b.val.val = v++z) (hv : v ≠ []) (hz : z ≠ []) :
    0 < (normalizedCobFlatten21 u L).length+v.length ∧
      (normalizedCobFlatten21 u L).length+v.length < (normalizedCobFlatten21 u (L++[b]++R)).length := by
  have he := congrArg List.length (normalizedCobFlatten_atRefinement21 u L R b v z hb)
  simp only [List.length_append] at he
  have hv' : 0 < v.length := List.length_pos_iff.mpr hv
  have hz' : 0 < z.length := List.length_pos_iff.mpr hz
  constructor <;> omega

theorem normalizedCobCleanWordDegree_flatten21 (xs : List (CleanBlock21 u)) :
    degree (normalizedCobCleanBlockDegree21 (u:=u)) xs =
      degree (susp J) (normalizedCobFlatten21 u xs) + (xs.length : ℤ) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change degree (susp J) b.val.val + 1 + degree normalizedCobCleanBlockDegree21 xs =
      degree (susp J) (b.val.val ++ normalizedCobFlatten21 u xs) + ((xs.length+1 : ℕ) : ℤ)
    rw [degree_append,ih]
    omega

theorem normalizedCobCleanPrefix_splitExponent21 (L R : List (CleanBlock21 u)) (b : CleanBlock21 u)
    (v z : List (Sigma J)) (hb : b.val.val = v++z) :
    degree (normalizedCobCleanBlockDegree21 (u:=u)) L + (degree (susp J) v+1) =
      degree (susp J) ((normalizedCobFlatten21 u (L++[b]++R)).take
        ((normalizedCobFlatten21 u L).length+v.length)) + (L.length : ℤ)+1 := by
  rw [normalizedCobCleanWordDegree_flatten21 u,normalizedCobFlatten_takeAtRefinement21 u L R b v z hb,
    degree_append]
  omega

#print axioms normalizedCobFlatten_length21
#print axioms normalizedCobCleanBlock_length_pos21
#print axioms normalizedCobFlatten_takeAtRefinement21
#print axioms normalizedCobFlatten_interiorAtRefinement21
#print axioms normalizedCobCleanWordDegree_flatten21
#print axioms normalizedCobCleanPrefix_splitExponent21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
