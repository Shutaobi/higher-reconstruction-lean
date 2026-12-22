import HigherReconstruction.DiagonalWalkSignedNeighborRows31

/-! Fold a nonempty finite list of already-signed anchor faces
into its first left, exact neighboring pairs, and last right.
No face is zero by assumption or by this rebracketing. -/
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe v
variable {A : Type v} [AddCommMonoid A]

theorem nativeSeamSignedNeighborFold31 (first : A × A) (rest : List (A × A)) :
    ((first::rest).map (fun z => z.1+z.2)).sum =
      first.1+(nativeSeamNeighborRows31 first rest).sum+(nativeSeamLastRow31 first rest).2 := by
  induction rest generalizing first with
  | nil => simp [nativeSeamNeighborRows31,nativeSeamLastRow31]
  | cons next rest ih =>
    change (first.1+first.2)+((next::rest).map (fun z => z.1+z.2)).sum =
      first.1+((next.1+first.2)+(nativeSeamNeighborRows31 next rest).sum)+(nativeSeamLastRow31 next rest).2
    rw [ih next]
    simpa only [add_assoc] using congrArg (fun z : A => first.1+z)
      (add_left_comm first.2 next.1 ((nativeSeamNeighborRows31 next rest).sum+
        (nativeSeamLastRow31 next rest).2))

#print axioms nativeSeamSignedNeighborFold31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
