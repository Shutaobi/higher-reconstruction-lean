import HigherReconstruction.KZRead
/-! The selected target coordinates are recovered from the actual map
on cohomology. In particular no identification of two independent
choices of minimal models is hidden in a literal singleton hypothesis. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation HHBarMap
open HHPrimitive HHPrimitive.COS
open scoped Classical
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5250
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T) (i : Slot.{u})


open HHPrimitive.Anchor
variable {X : Live k} (Q : Frame X) (p : COS.Zigzag X.val (S.liveEnd i).val)

def selected : Letters k Q.I ≃ₗ[k] Letters k (S.Cut i) :=
  Q.mark.trans ((DFinsupp.mapRange.linearEquiv fun n => p.equiv n).trans (S.endMark i).symm)

theorem selected_single (j : Q.I) (n : ℤ) (x : COS.H X.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x) :
    S.selected i Q p (Finsupp.single j 1) =
      S.cornerRow i n (Assemble.readPath D.dg (S.labels.obj i) p n x) := by
  apply (S.endMark i).injective
  rw [S.corner_mark,selected,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,src]
  have eq : Assemble.grade (D.dg.atLabel (S.labels.obj i)) n
      (Assemble.readPath D.dg (S.labels.obj i) p n x) = p.equiv n x :=
    (Assemble.grade _ n).apply_symm_apply _
  rw [eq]
  exact grade_single (α:=fun n => COS.H X.val n) (β:=fun n => COS.H (S.liveEnd i).val n)
    (fun n => p.equiv n) n x

theorem selected_whole (j : Q.I) (n : ℤ) (x : COS.H X.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x) :
    Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩
      (S.selected i Q p (Finsupp.single j 1)) =
      S.row i i n (Assemble.readPath D.dg (S.labels.obj i) p n x) := by
  rw [S.selected_single i Q p j n x src,S.corner_whole]

theorem column_iff (j : Q.I) (n : ℤ) (x : COS.H X.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x)
    (y : Letters k (S.Cut i)) (ht : ∀ a ∈ y.support, S.labels.degree a.val = n-1) :
    y = S.selected i Q p (Finsupp.single j 1) ↔
      S.readEnd i y n = Assemble.readPath D.dg (S.labels.obj i) p n x := by
  rw [S.selected_single i Q p j n x src]
  exact S.corner_iff i y n ht _

theorem selected_unit
    (src : Q.mark (Finsupp.single Q.unit 1) =
      DFinsupp.single 0 (Periodic.cls X.val 0 (Periodic.unitCy X.val))) :
    S.selected i Q p (Finsupp.single Q.unit 1) = Finsupp.single (S.unitCut i) 1 := by
  rw [S.selected_single i Q p Q.unit 0 _ src]
  rw [Assemble.read_one,S.corner_unit]

theorem unary_of_read (f : List Q.I → Letters k (S.Cut i))
    (g : ∀ j, ∀ a ∈ (f [j]).support, S.labels.degree a.val = Q.wt j)
    (r : ∀ j, ∃ x : COS.H X.val (Q.wt j+1),
      Q.mark (Finsupp.single j 1) = DFinsupp.single (Q.wt j+1) x ∧
      S.readEnd i (f [j]) (Q.wt j+1) =
        Assemble.readPath D.dg (S.labels.obj i) p (Q.wt j+1) x) :
    unary f = (S.selected i Q p).toLinearMap := by
  apply Finsupp.lhom_ext
  intro j a
  rw [show Finsupp.single j a = a • Finsupp.single j (1:k) by simp,map_smul,map_smul]
  congr 1
  rw [unary_single]
  obtain ⟨x,hx,h⟩ := r j
  exact (S.column_iff i Q p j (Q.wt j+1) x hx (f [j])
    (fun b hb => (g j b hb).trans (by omega))).mpr h

#print axioms selected
#print axioms selected_single
#print axioms selected_whole
#print axioms column_iff
#print axioms selected_unit
#print axioms unary_of_read
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end
