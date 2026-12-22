import HigherReconstruction.DiagonalWalkRecursion

/-! Exact positions of adjacent signed face pairs in a finite
ordered anchor list. A row carries its already-signed left and
right contributions. At a gap the later left contribution is
placed first, exactly as in the original adjacent collapse read. -/
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe v
variable {A : Type v}

def nativeSeamNeighborRows31 [Add A] (first : A × A) : List (A × A) → List A
  | [] => []
  | next::rest => (next.1+first.2)::nativeSeamNeighborRows31 next rest

def nativeSeamLastRow31 (first : A × A) : List (A × A) → A × A
  | [] => first
  | next::rest => nativeSeamLastRow31 next rest

theorem nativeSeamNeighborRows_length31 [Add A]
    (first : A × A) (rest : List (A × A)) :
    (nativeSeamNeighborRows31 first rest).length=rest.length := by
  induction rest generalizing first with
  | nil => rfl
  | cons next rest ih =>
    change (nativeSeamNeighborRows31 next rest).length+1=rest.length+1
    exact congrArg (·+1) (ih next)

theorem nativeSeamNeighborRows_get31 [Add A]
    (first : A × A) (rest : List (A × A)) (i : Fin rest.length) :
    (nativeSeamNeighborRows31 first rest)[i.val]'(by
      rw [nativeSeamNeighborRows_length31]
      exact i.isLt) =
      (rest[i.val]'i.isLt).1 +
        ((first::rest)[i.val]'(Nat.lt_succ_of_lt i.isLt)).2 := by
  induction rest generalizing first with
  | nil => exact Fin.elim0 i
  | cons next rest ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih next j

theorem nativeSeamLastRow_snoc31
    (first last : A × A) (rest : List (A × A)) :
    nativeSeamLastRow31 first (rest++[last])=last := by
  induction rest generalizing first with
  | nil => rfl
  | cons next rest ih => exact ih next

#print axioms nativeSeamNeighborRows_length31
#print axioms nativeSeamNeighborRows_get31
#print axioms nativeSeamLastRow_snoc31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
