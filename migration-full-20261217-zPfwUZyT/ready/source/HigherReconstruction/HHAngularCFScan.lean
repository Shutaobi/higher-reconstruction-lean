import HigherReconstruction.HHAngularCFCount
/-! Reindex source blocks by actual directed edges. -/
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

open HigherReconstruction.ContactFormal.BarAdjacent
open Star.Occurrence
namespace Flags
variable {V : Type*} [AddCommMonoid V]


variable (D : Ground k m) (I : Type)
def scan : (Slot D.b m → I) ≃ Assignment I D.source where
  toFun c i t := c (D.ordering i t).val
  invFun a e := a (D.frame.src e) ((D.ordering _).symm ⟨e,rfl⟩)
  left_inv c := by
    funext e
    simp only [Equiv.apply_symm_apply]
  right_inv a := by
    funext i t
    suffices z : ∀ p : {e // D.frame.src e = i},
        a (D.frame.src p.val) ((D.ordering _).symm ⟨p.val,rfl⟩) = a i ((D.ordering i).symm p) by
      simpa only [Equiv.symm_apply_apply] using z (D.ordering i t)
    rintro ⟨e,rfl⟩
    rfl

variable {I} [Fintype I] [DecidableEq I] (v : Slot D.b m → I)

def paintEdges (v : Slot D.b m → I) : Colour D.b m I := some ∘ v

theorem count_fiber (i : Fin (D.b+1)) (x : I) :
    countColor (scan D I v i) x =
      (fibre D.frame (paintEdges D v) i (some x)).card := by
  apply Finset.card_bij (fun t _ => (D.ordering i t).val)
  · intro t ht
    have h := (mem_filter.mp ht).2
    simp [fibre,outgoing,(D.ordering i t).property,paintEdges]
    exact h
  · intro a _ b _ h
    exact (D.ordering i).injective (Subtype.ext h)
  intro e he
  have p : D.frame.src e = i := (mem_filter.mp (mem_filter.mp he).1).2
  have q : v e = x := Option.some.inj (mem_filter.mp he).2
  refine ⟨(D.ordering i).symm ⟨e,p⟩,?_,?_⟩
  · simp [scan,q]
  · rw [Equiv.apply_symm_apply]

theorem trace_eq :
    trace D.source (scan D I v) =
      (serial D.ordering).map (fun e => ((D.target e).val,v e)) := by
  unfold trace serial
  rw [List.map_flatMap,List.flatMap_def]
  rw [← List.ofFn_id (n:=D.b+1),List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply,blockList,List.map_ofFn]
  rfl

theorem bind_iff (j : Fin (D.b+1) → Key I) (hj : ∀ i,(j i).s = ∅)
    (hr : ∀ i,(j i).r = 1) :
    inputs D.source (scan D I v) = List.ofFn j ↔
      binds D.frame (paintEdges D v) (profile j) := by
  have ni (i : Fin (D.b+1)) : fibre D.frame (paintEdges D v) i none = ∅ := by
    ext e; simp [fibre,paintEdges]
  rw [inputs,List.ofFn_injective.eq_iff]
  constructor
  · intro h i
    constructor
    · intro x
      rw [← count_fiber,count]
      exact congrArg (fun y : Key I => y.e x) (congrFun h i)
    · simp [ni,profile,hj,Weight.eta]
  intro h
  funext i
  have e : Smith.ind (scan D I v i) = (j i).e := by
    ext x
    rw [← count,count_fiber]
    exact (h i).1 x
  rw [indexed,e]
  exact (congrArg₂ (fun s r => (⟨s,r,(j i).e⟩ : Key I)) (hj i) (hr i)).symm

theorem number_eq (j : Fin (D.b+1) → Key I) (e : binds D.frame (paintEdges D v) (profile j)) :
    number D.source (scan D I v) = multiplicity (profile j) := by
  unfold number copies multiplicity
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro x _
  rw [← count,count_fiber,(e i).1]

#print axioms scan
#print axioms count_fiber
#print axioms trace_eq
#print axioms bind_iff
#print axioms number_eq
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
