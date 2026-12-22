import HigherReconstruction.HHBarCharBody

/-!
Split off one letter by the actual left contraction and its CAR
derivative.  Ordered expansion has a binary choice for each omitted
letter, with degree dropping by one on every selected branch.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}


theorem split_restore {i : I} (z : body k T (insert i S) n)
    (w : body k T (insert i S) (n-1)) :
    lower k i (z.val + c (P k I) i * w.val) = w.val := by
  rw [map_add,lower_c,if_pos rfl,z.property.2 i (Finset.mem_insert_self _ _),
    w.property.2 i (Finset.mem_insert_self _ _),mul_zero,sub_zero,zero_add]

def peel (k : Type*) [Field k] (T : Finset I) (hi : i ∉ S) (n : ℤ) :
    body k T S n ≃ₗ[k] (body k T (insert i S) n × body k T (insert i S) (n-1)) where
  toFun z := (⟨_,no_letter hi z.property⟩,⟨_,body_lower z.property i⟩)
  invFun p := ⟨p.1.val + c (P k I) i * p.2.val,(body k T S n).add_mem
    (body_insert.mp p.1.property).1 (body_letter hi p.2.property)⟩
  left_inv z := Subtype.ext (sub_add_cancel _ _)
  right_inv p := by
    have e := split_restore p.1 p.2
    exact Prod.ext (Subtype.ext (show p.1.val + c (P k I) i * p.2.val -
      c (P k I) i * lower k i (p.1.val + c (P k I) i * p.2.val) = p.1.val by
      rw [e,add_sub_cancel_right])) (Subtype.ext e)
  map_add' z w := by
    apply Prod.ext
    · apply Subtype.ext
      change z.val+w.val-c (P k I) i * lower k i (z.val+w.val) =
        (z.val-c (P k I) i * lower k i z.val) + (w.val-c (P k I) i * lower k i w.val)
      rw [map_add,mul_add]; abel
    · exact Subtype.ext (map_add (lower k i) z.val w.val)
  map_smul' r z := by
    apply Prod.ext
    · apply Subtype.ext
      change r • z.val - c (P k I) i * lower k i (r • z.val) =
        r • (z.val - c (P k I) i * lower k i z.val)
      rw [coeff_smul,coeff_smul,map_smul,mul_smul_comm,smul_sub]
    · exact Subtype.ext (map_smul (overK (lower k i)) r z.val)

/-- A choice of a subset of the given ordered letters. -/
def Mask : List I → Type
  | [] => Unit
  | _::l => Mask l × Bool

def out (n : ℤ) : (l : List I) → Mask l → ℤ
  | [], _ => n
  | _::l, m => if m.2 then out (n-1) l m.1 else out n l m.1

abbrev Coefficients (k : Type*) [Field k] (T : Finset I) (l : List I) (n : ℤ) :=
  ∀ m : Mask l, body k T T (out n l m)

def merge (k : Type*) [Field k] (T : Finset I) (i : I) (l : List I) (n : ℤ) :
    (Coefficients k T l n × Coefficients k T l (n-1)) ≃ₗ[k] Coefficients k T (i::l) n where
  toFun z := by
    intro m
    change Mask l × Bool at m
    rcases m with ⟨m,_|_⟩
    · exact z.1 m
    · exact z.2 m
  invFun z := (fun m => z (m,false), fun m => z (m,true))
  left_inv _ := rfl
  right_inv z := by
    funext m
    change Mask l × Bool at m
    rcases m with ⟨m,_|_⟩ <;> rfl
  map_add' _ _ := by
    funext m
    change Mask l × Bool at m
    rcases m with ⟨m,_|_⟩ <;> rfl
  map_smul' _ _ := by
    funext m
    change Mask l × Bool at m
    rcases m with ⟨m,_|_⟩ <;> rfl

def expand (k : Type*) [Field k] (T : Finset I) (l : List I) (S : Finset I)
    (h : l.Nodup) (d : ∀ i ∈ l, i ∉ S) (e : S ∪ l.toFinset = T) (n : ℤ) :
    body k T S n ≃ₗ[k] Coefficients k T l n := by
  induction l generalizing S n with
  | nil =>
    simp only [List.toFinset_nil,Finset.union_empty] at e
    subst S
    exact {
      toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    have hd : ∀ j ∈ l, j ∉ insert i S := by
      intro j hj h'
      rcases Finset.mem_insert.mp h' with rfl|g
      · exact hi hj
      · exact d j (List.mem_cons_of_mem _ hj) g
    have he : insert i S ∪ l.toFinset = T := by
      rw [List.toFinset_cons,Finset.union_insert] at e
      rw [Finset.insert_union,e]
    exact (peel k T (d i List.mem_cons_self) n).trans
      (((ih _ hl hd he n).prodCongr (ih _ hl hd he (n-1))).trans (merge k T i l n))

#print axioms peel
#print axioms expand
end Axis
end HigherReconstruction.Characteristic.K
