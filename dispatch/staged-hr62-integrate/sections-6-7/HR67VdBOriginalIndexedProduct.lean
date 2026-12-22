import HigherReconstruction.HR67VdBLeftIndexedLayerRight
import HigherReconstruction.HR67GZOriginalLengthCoordinateReindex

/-! The product of the actual indexed layer equivalences, reindexed
to the literal original path product. This supplies the additive
map and inverse on every word. It does not supply multiplicativity,
continuity for the source topology, or compatibility with d. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)
  (P : ∀ n : ℕ, VdBLeftIndexedLayer (k:=k) q n)

def vdBOriginalIndexedProductByLength :
    letI : ∀ n : ℕ, AddCommGroup (P n).carrier := fun n => (P n).add
    (∀ n, (P n).carrier) ≃+ (∀ n, OriginalLengthWord q n → k) := by
  letI : ∀ n : ℕ, AddCommGroup (P n).carrier := fun n => (P n).add
  exact
    { toFun := fun x n => (P n).readAddEquiv (x n)
      invFun := fun y n => ((P n).readAddEquiv).symm (y n)
      left_inv := fun x => funext fun n => ((P n).readAddEquiv).symm_apply_apply (x n)
      right_inv := fun y => funext fun n => ((P n).readAddEquiv).apply_symm_apply (y n)
      map_add' := fun x y => funext fun n => map_add ((P n).readAddEquiv) (x n) (y n) }

def vdBOriginalIndexedProductCoordinates :
    letI : ∀ n : ℕ, AddCommGroup (P n).carrier := fun n => (P n).add
    (∀ n, (P n).carrier) ≃+ (q.Path → k) := by
  letI : ∀ n : ℕ, AddCommGroup (P n).carrier := fun n => (P n).add
  exact (vdBOriginalIndexedProductByLength q P).trans ((originalLengthCoordinates (k:=k) q).symm.toAddEquiv)

theorem vdBOriginalIndexedProductCoordinates_read (x : ∀ n, (P n).carrier) (p : q.Path) :
    letI : ∀ n : ℕ, AddCommGroup (P n).carrier := fun n => (P n).add
    vdBOriginalIndexedProductCoordinates q P x p =
      (P p.arrows.length).read (x p.arrows.length) ⟨p, rfl⟩ := rfl

theorem vdBOriginalIndexedProductCoordinates_inverse_read (f : q.Path → k) (n : ℕ)
    (p : OriginalLengthWord q n) :
    letI : ∀ n : ℕ, AddCommGroup (P n).carrier := fun n => (P n).add
    (P n).read ((vdBOriginalIndexedProductCoordinates q P).symm f n) p = f p.val := by
  letI : ∀ m : ℕ, AddCommGroup (P m).carrier := fun m => (P m).add
  let F : OriginalLengthWord q n → k := fun z => f z.val
  change (P n).readAddEquiv ((P n).readAddEquiv.symm F) p = F p
  exact congrFun ((P n).readAddEquiv.apply_symm_apply F) p

#print axioms vdBOriginalIndexedProductCoordinates
#print axioms vdBOriginalIndexedProductCoordinates_read
#print axioms vdBOriginalIndexedProductCoordinates_inverse_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
