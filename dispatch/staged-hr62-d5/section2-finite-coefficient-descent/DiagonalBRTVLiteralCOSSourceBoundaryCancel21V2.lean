import HigherReconstruction.DiagonalBRTVLiteralCOSSourceNeighborCancel21

/-! At a unit in the first or last position, the one surviving source
insertion is exactly the endpoint split which removes the singleton
unit. This is the differential cancellation in the actual quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def projectedCobOneBlockLinear21 :
    Words k (Sigma J) →ₗ[k] NormalizedBlockAlgebra21 k u :=
  (normalizedBlockMk21 (k:=k) u).toLinearMap.comp (bareCobOneBlockLinear21 k)

theorem projectedCobOneBlockLinear_word21 (w : List (Sigma J)) :
    projectedCobOneBlockLinear21 (k:=k) u (word w) = projectedCobOneBlock21 (k:=k) u w :=
  congrArg (fun z => normalizedBlockMk21 (k:=k) u z) (bareCobOneBlockLinear_word21 (k:=k) w)

theorem projectedCobSplit_read21 (l r : List (Sigma J)) :
    normalizedBlockMk21 (k:=k) u (bareCobSplit21 k l r) =
      koszulSign k (degree (susp J) l + 1 - 1) •
        (projectedCobOneBlock21 (k:=k) u l * projectedCobOneBlock21 (k:=k) u r) := by
  simp only [bareCobSplit21,map_smul,map_mul,projectedCobOneBlock21]

variable {m : Ops k (Sigma J)} (st : StrictMinimal (susp J) u m)

include st in
theorem cosFirstUnitInsertion_eq_split21 (a : Sigma J) (r : List (Sigma J)) :
    projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m ([],[u,a],r)) =
      normalizedBlockMk21 (k:=k) u (bareCobSplit21 k [u] (a::r)) := by
  have e : degree (susp J) [u] = -1 := by
    simpa [degree] using st.unit_degree ()
  have eu : degree (susp J) [u] + 1 - 1 = -1 := by omega
  have h : m [u,a] = Finsupp.single a (-1) := st.lunit a
  rw [cosInsertAt_single_coefficient21 m [] [u,a] r a (-1) h,map_smul,
    projectedCobOneBlockLinear_word21,projectedCobSplit_read21,
    projectedCobOneBlock_unit21,one_mul,eu]
  change (koszulSign k 0 * (-1)) • projectedCobOneBlock21 (k:=k) u (a::r) =
    koszulSign k (-1) • projectedCobOneBlock21 (k:=k) u (a::r)
  rw [BarDesuspension.sign_zero,BarDesuspension.sign_neg_one,one_mul]

include st in
theorem cosLastUnitInsertion_eq_split21 (l : List (Sigma J)) (a : Sigma J) :
    projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m (l,[a,u],[])) =
      normalizedBlockMk21 (k:=k) u (bareCobSplit21 k (l++[a]) [u]) := by
  have ea : degree (susp J) [a] = susp J a := by simp [degree]
  have hd : degree (susp J) (l++[a]) + 1 - 1 = degree (susp J) l + susp J a := by
    rw [degree_append]
    omega
  have h : m [a,u] = Finsupp.single a (koszulSign k (susp J a)) := st.runit a
  rw [cosInsertAt_single_coefficient21 m l [a,u] [] a _ h,map_smul,
    projectedCobOneBlockLinear_word21,projectedCobSplit_read21,
    projectedCobOneBlock_unit21,mul_one,hd,koszulSign_add,List.append_nil]

#print axioms projectedCobOneBlockLinear_word21
#print axioms projectedCobSplit_read21
#print axioms cosFirstUnitInsertion_eq_split21
#print axioms cosLastUnitInsertion_eq_split21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
