import HigherReconstruction.DiagonalSelectedTwResolution
import HigherReconstruction.DiagonalSelectedTwCanonical
/-! Finite upper-triangular closure in a merely pretriangulated dg
category. No raw sum, representative matrix units, chosen ladder or
target-side retract is input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita PointRecovery.Morita.Table.Suffix DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {N : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 7000

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N) (a : Fin 4)
    (δ : Mat k A N)

local notation "slot" => L.atSlot a
local notation "Yslot" => Y.obj ∘ objects ∘ L.atSlot a
local notation "Q" => P.yoneda Y L a δ

variable (z : Lifted L a P.F D.inc D.g D.raw δ)
include z

theorem flat_row (i : Fin N) (S : List (Fin N)) (cut : List.IsSuffix (i::S) (active L a)) :
    FlatRow S.toFinset (Q) i := by
  intro j _
  refine Eq.trans ?_ (P.yoneda_flat Y L a δ z i j)
  congr 1
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  have hzero : Q i v = 0 := by
    by_cases h : v = i
    · subst v; exact P.yoneda_upper Y L a δ z _ _ le_rfl
    · have h' : v ∉ S := fun e => hv (List.mem_toFinset.mpr e)
      exact P.yoneda_closed Y L a δ z (i::S) cut i (by simp) v (by simp [h,h'])
  rw [hzero,map_zero,LinearMap.zero_apply]

theorem actual_attach (i : Fin N) (S : List (Fin N)) (cut : List.IsSuffix (i::S) (active L a))
    {V Z : M.Obj} (A' : Span M.dg (Yslot) (Q) S.toFinset V) (s : Down M.dg Z V) :
    (A'.f s (P.flat_row Y L a δ z i S cut)).val =
      M.dg.m (show (1:ℤ) + -1 = 0 by decide)
        (∑ j ∈ S.toFinset, M.dg.m (add_zero 1) (P.openedRow Y L a δ i S j) (A'.p j)) s.e.val := by
  have e : (Q) i = P.openedRow Y L a δ i S :=
    funext fun j => P.opened Y L a δ z i S cut j
  rw [← e]
  rfl

variable (hc : M.dg.Pretriangulated) (gen : O)
    (cells : ∀ i ∈ L.active a, M.dg.GrSplit (Y.obj (objects (L.atSlot a i))) (Y.obj (objects gen)) (L.shift (L.atSlot a i)))
include hc cells

theorem virtual_order (S : List (Fin N)) (cut : List.IsSuffix S (active L a)) :
    ∃ V, Nonempty (Span M.dg (Yslot) (Q) S.toFinset V) ∧
      OrderedCells M (Y.obj (objects gen)) (S.map (Yslot)) V := by
  induction S with
  | nil =>
    obtain ⟨V,s,_⟩ := UnitPair.zero_object hc.2 (Y.obj (objects gen))
    exact ⟨V,⟨Span.empty M.dg _ (Q) V⟩,.empty s⟩
  | cons i S ih =>
    have nd : (i::S).Nodup := by
      obtain ⟨r,e⟩ := cut
      have h : (r ++ i :: S).Nodup := by rw [e]; exact Finset.sort_nodup _ _
      exact (List.nodup_append.mp h).2.1
    have sort : (i::S).Pairwise (· ≤ ·) := by
      obtain ⟨r,e⟩ := cut
      have h : (r ++ i :: S).Pairwise (· ≤ ·) := by rw [e]; exact Finset.sort_sorted _ _
      exact (List.pairwise_append.mp h).2.1
    have hi : i ∉ S.toFinset := fun v => (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp v)
    have hz : ∀ j ∈ insert i S.toFinset, Q j i = 0 := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact P.yoneda_upper Y L a δ z _ _ le_rfl
      · exact P.yoneda_upper Y L a δ z _ _ ((List.pairwise_cons.mp sort).1 _ (List.mem_toFinset.mp hj))
    obtain ⟨V,⟨A'⟩,ord⟩ := ih (suffix_drop cut)
    obtain ⟨Z,zs⟩ := hc.1 V (-1)
    obtain ⟨s⟩ := Down.available zs
    have flat := P.flat_row Y L a δ z i S cut
    obtain ⟨B,c,eq,rep⟩ := hc.2 _ _ (A'.f s flat)
    obtain ⟨w⟩ := UnitPair.obtain_pair rep
    have mem : i ∈ L.active a := (Finset.mem_sort _).mp (cut.subset (List.mem_cons_self ..))
    obtain ⟨e,e',he,_⟩ := zs
    rw [List.toFinset_cons]
    exact ⟨B,⟨A'.extend s hi hz flat eq rep w⟩,
      .cell ord (cells i mem) ⟨e,e',he⟩ ⟨c,rep⟩⟩

theorem virtual_selected (mark : O)
    (R : Table.Suffix.Witness M.dg (Yslot) (Q) (L.active a) (Y.obj (objects mark))) :
    M.dg.Hull (Y.obj (objects gen)) (Y.obj (objects mark)) := by
  have cut : List.IsSuffix (active L a) (active L a) := ⟨[],rfl⟩
  obtain ⟨V,⟨A'⟩,ord⟩ := P.virtual_order Y L a δ z hc gen cells _ cut
  have eq : (active L a).toFinset = L.active a := Finset.sort_toFinset _ _
  rw [eq] at A'
  exact .summand (R.span_split A') ord.hull

#print axioms actual_attach
#print axioms virtual_order
#print axioms virtual_selected
end Whole
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
