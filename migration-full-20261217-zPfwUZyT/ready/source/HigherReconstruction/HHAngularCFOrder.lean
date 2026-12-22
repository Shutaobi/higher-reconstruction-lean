import HigherReconstruction.HHAngularCFSupport
/-! Reorient the representative of each top edge set so its
right-to-left differential order agrees with the actual Sheet
serialization used by the pure compiler. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

abbrev Ordering (G : Graph b m) := ∀ i,Fin (G.valence i) ≃ {e // G.src e = i}

def bySource (G : Graph b m) : Ordering G := fun i =>
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype,Graph.valence])).symm

def blockList (o : Ordering G) (i : Fin (b+1)) :=
  List.ofFn fun t => (o i t).val

theorem in_block (o : Ordering G) (i : Fin (b+1)) (e : Slot b m) :
    e ∈ blockList o i ↔ G.src e = i := by
  rw [blockList,List.mem_ofFn]
  constructor
  · rintro ⟨u,rfl⟩
    exact (o i u).property
  intro a
  exact ⟨(o i).symm ⟨e,a⟩,congrArg Subtype.val ((o i).apply_symm_apply ⟨e,a⟩)⟩

def serial (o : Ordering G) := (List.finRange (b+1)).flatMap (blockList o)

theorem serial_unique (o : Ordering G) : (serial o).Nodup := by
  rw [serial,List.nodup_flatMap]
  constructor
  · intro i _
    exact List.nodup_ofFn.mpr fun _ _ e => (o i).injective (Subtype.ext e)
  refine (List.pairwise_lt_finRange _).imp ?_
  intro i j h e he he'
  exact h.ne (((in_block o i e).mp he).symm.trans ((in_block o j e).mp he'))

theorem serial_total (o : Ordering G) (e : Slot b m) : e ∈ serial o :=
  List.mem_flatMap.mpr ⟨G.src e,List.mem_finRange _,(in_block o _ _).mpr rfl⟩

private def vector {A : Type} (l : List A) (a : l.Nodup) (e : ∀ i,i ∈ l) : Fin l.length ≃ A :=
  Equiv.ofBijective l.get ⟨List.nodup_iff_injective_get.mp a,
    fun i => List.mem_iff_get.mp (e i)⟩

private theorem perm_exists {A : Type} (l t : List A) (a : l.Nodup) (e : ∀ i,i ∈ l)
    (f : t.Nodup) (u : ∀ i,i ∈ t) :
    ∃ π : Equiv.Perm A,l.map π = t := by
  have len := (Fintype.card_congr ((vector l a e).trans (vector t f u).symm))
  rw [Fintype.card_fin,Fintype.card_fin] at len
  let π := (vector l a e).symm.trans ((finCongr len).trans (vector t f u))
  have q (i : Fin l.length) : π (l.get i) = t.get (Fin.cast len i) := by
    change ((finCongr len).trans (vector t f u)) ((vector l a e).symm ((vector l a e) i)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨π,?_⟩
  conv_lhs => rw [← List.ofFn_get l,List.map_ofFn]
  rw [List.ofFn_congr len]
  conv_rhs => rw [← List.ofFn_get t]
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,q,Fin.cast_cast,Fin.cast_refl]
  rfl

def reorder (o : Ordering G) : Equiv.Perm (Slot b m) :=
  Classical.choose (perm_exists (reverseSlots b m) (serial o) slots_unique
    slots_total (serial_unique o) (serial_total o))

theorem reorder_eq (o : Ordering G) :
    (reverseSlots b m).map (reorder o) = serial o :=
  Classical.choose_spec (perm_exists (reverseSlots b m) (serial o) slots_unique
    slots_total (serial_unique o) (serial_total o))

#print axioms bySource
#print axioms in_block
#print axioms serial_unique
#print axioms serial_total
#print axioms reorder_eq
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
