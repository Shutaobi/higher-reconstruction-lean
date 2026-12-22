import HigherReconstruction.HHAngularCFOrder
/-! The same ground directed graph, numbered by the consecutive
blocks of its sources in reverse operator order. -/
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


def pull (G : Graph b m) (π : Equiv.Perm (Slot b m)) : Graph b m where
  src := G.src ∘ π
  dst := G.dst ∘ π
  proper e := G.proper (π e)
  simple := fun _ _ h => π.injective (G.simple h)

variable (G : Graph b m) (π : Equiv.Perm (Slot b m))

theorem edges_pull : edges (pull G π) = edges G := by
  apply Subtype.ext
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨π i,mem_univ _,rfl⟩
  intro h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  obtain ⟨j,rfl⟩ := π.surjective i
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

def permuteAt (i : Fin (b+1)) :
    {e // G.src e = i} ≃ {e // (pull G π).src e = i} where
  toFun e := ⟨π.symm e.val,by simp [pull,e.property]⟩
  invFun e := ⟨π e.val,e.property⟩
  left_inv e := Subtype.ext (π.apply_symm_apply e.val)
  right_inv e := Subtype.ext (π.symm_apply_apply e.val)

theorem valence_pull (i : Fin (b+1)) : G.valence i = (pull G π).valence i :=
  by simpa only [Fintype.card_subtype,Graph.valence] using Fintype.card_congr (permuteAt G π i)

def pullOrder (o : Ordering G) : Ordering (pull G π) := fun i =>
  (finCongr (valence_pull G π i).symm).trans ((o i).trans (permuteAt G π i))

theorem pull_list (o : Ordering G) (i : Fin (b+1)) :
    blockList (pullOrder G π o) i = (blockList o i).map π.symm := by
  rw [blockList,blockList,List.map_ofFn,List.ofFn_congr (valence_pull G π i).symm]
  apply congrArg List.ofFn
  funext t
  change π.symm (o i (Fin.cast (valence_pull G π i).symm (Fin.cast (valence_pull G π i) t))).val = _
  rw [Fin.cast_cast,Fin.cast_refl]
  rfl

theorem pull_serial (o : Ordering G) :
    serial (pullOrder G π o) = (serial o).map π.symm := by
  rw [serial,serial,List.map_flatMap]
  apply congrArg (fun f => (List.finRange (b+1)).flatMap f)
  funext i
  exact pull_list G π o i

def preferred (G : Graph b m) := pull G (reorder (bySource G))

def preferredOrder (G : Graph b m) : Ordering (preferred G) :=
  pullOrder G (reorder (bySource G)) (bySource G)

theorem preferred_serial :
    serial (preferredOrder G) = reverseSlots b m := by
  rw [preferredOrder,pull_serial,← reorder_eq,List.map_map]
  simp

theorem Eligible.pullback (a : Eligible G) : Eligible (pull G π) where
  higher := a.higher
  target e := a.target (π e)
  hit t := by
    obtain ⟨i,h⟩ := a.hit t
    exact ⟨π.symm i,by simpa only [pull,Function.comp_apply,Equiv.apply_symm_apply] using h⟩
  val i := by rw [← valence_pull];exact a.val i

theorem Eligible.prefer (a : Eligible G) : Eligible (preferred G) :=
  a.pullback G (reorder (bySource G))

#print axioms edges_pull
#print axioms valence_pull
#print axioms pull_list
#print axioms pull_serial
#print axioms preferred_serial
#print axioms Eligible.prefer
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
