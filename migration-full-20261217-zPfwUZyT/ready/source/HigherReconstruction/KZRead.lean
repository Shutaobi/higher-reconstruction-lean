import HigherReconstruction.KZFrame
/-! The original category row, literally restricted to its own corner,
is the inverse image of a single homogeneous cohomology class. -/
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


def cornerRow (n : ℤ) (x : S.space i i n) : Letters k (S.Cut i) :=
  restrictRow S.matrixIncidence i i (S.row i i n x)

theorem corner_whole (n : ℤ) (x : S.space i i n) :
    Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩ (S.cornerRow i n x) =
      S.row i i n x :=
  same_read S.matrixIncidence i (m:=fun _ => S.row i i n x) []
    (fun a ha => (S.typed i i n x a ha).1)

theorem corner_read (n : ℤ) (x : S.space i i n) :
    S.readEnd i (S.cornerRow i n x) = DFinsupp.single n x := by
  apply DFinsupp.ext
  intro r
  apply (S.basis i i r).repr.injective
  apply Finsupp.ext
  intro b
  rw [S.read_coeff]
  change S.row i i n x (S.place i i r b) = _
  rw [row]
  by_cases h : r = n
  · subst r
    rw [DFinsupp.single_eq_same,Finsupp.embDomain_apply]
  · have e : S.place i i r b ∉ Set.range (S.place i i n) := by
      rintro ⟨z,g⟩
      exact h (congrArg (fun y : S.labels.Label => y.2.1) g).symm
    rw [Finsupp.embDomain_notin_range _ _ _ e,DFinsupp.single_eq_of_ne h,
      map_zero,Finsupp.zero_apply]

theorem grade_single {α β : ℤ → Type u} [∀ r, AddCommGroup (α r)]
    [∀ r, AddCommGroup (β r)] [∀ r, Module k (α r)] [∀ r, Module k (β r)]
    (f : ∀ r, α r ≃ₗ[k] β r) (n : ℤ) (x : α n) :
    DFinsupp.mapRange.linearEquiv f (DFinsupp.single n x) = DFinsupp.single n (f n x) := by
  apply DFinsupp.ext
  intro r
  change f r ((DFinsupp.single n x : Π₀ j, α j) r) = _
  by_cases h : r = n
  · subst r
    rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne h,map_zero]

theorem corner_mark (n : ℤ) (x : S.space i i n) :
    S.endMark i (S.cornerRow i n x) =
      DFinsupp.single n (Assemble.grade (D.dg.atLabel (S.labels.obj i)) n x) := by
  rw [endMark,LinearEquiv.trans_apply,S.corner_read]
  exact grade_single (α:=fun n => S.space i i n)
    (β:=fun n => COS.H (S.liveEnd i).val n)
    (fun n => Assemble.grade (D.dg.atLabel (S.labels.obj i)) n) n x

theorem corner_unit :
    S.cornerRow i 0 (D.dg.ident (S.labels.obj i)) =
      Finsupp.single (S.unitCut i) 1 := by
  apply (S.readEnd i).injective
  rw [S.corner_read,S.read_unit]

theorem corner_iff (v : Letters k (S.Cut i)) (n : ℤ)
    (ht : ∀ a ∈ v.support, S.labels.degree a.val = n-1) (x : S.space i i n) :
    v = S.cornerRow i n x ↔ S.readEnd i v n = x := by
  constructor
  · intro e
    rw [e,S.corner_read,DFinsupp.single_eq_same]
  · intro e
    apply (S.endMark i).injective
    rw [S.endMark_grade i v n ht,S.corner_mark,S.endMark_at,e]

#print axioms cornerRow
#print axioms corner_whole
#print axioms corner_read
#print axioms grade_single
#print axioms corner_mark
#print axioms corner_unit
#print axioms corner_iff
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end
