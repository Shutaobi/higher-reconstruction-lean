import HigherReconstruction.DiagonalWalkBoundaryEquivalence

/-! # The literal quotient of signed Hochschild cycles and restriction

This is the quotient by the existing all-word coboundary relation,
not a chosen presentation of an ambient comparison model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {F : L.Embedding M}
  {p : ℤ}

set_option maxHeartbeats 510000

def boundarySetoid (L : Table.{u,v,w} k S) (p : ℤ) : Setoid (Cycle L (p+1)) where
  r c e := CohomologousAt (p:=p) c e
  iseqv := cohomologousAt_equivalence (L:=L) p

abbrev WalkHH (L : Table.{u,v,w} k S) (p : ℤ) :=
  Quotient (boundarySetoid L p)

def classAt (c : Cycle L (p+1)) : WalkHH L p :=
  Quotient.mk (boundarySetoid L p) c

theorem classAt_eq {c e : Cycle L (p+1)} :
    classAt (p:=p) c = classAt (p:=p) e ↔ CohomologousAt (p:=p) c e := by
  constructor
  · intro h
    exact @Quotient.exact _ (boundarySetoid L p) c e h
  · intro h
    exact @Quotient.sound _ (boundarySetoid L p) c e h

/-- The actual cochain restriction descends using the same explicit
restricted boundary witness on each homogeneous word. -/
def restrictClassAt (q : Total F) (p : ℤ) : WalkHH M p → WalkHH L p :=
  Quotient.lift
    (fun c : Cycle M (p+1) => classAt (p:=p) (Cycle.restrict q c))
    (fun c e h => (classAt_eq (p:=p)).2
      (CohomologousAt.restrict (p:=p) (c:=c) (e:=e) q h))

theorem restrictClassAt_classAt (q : Total F) (p : ℤ) (c : Cycle M (p+1)) :
    restrictClassAt q p (classAt (p:=p) c) = classAt (p:=p) (Cycle.restrict q c) := rfl

/-- No map can be identified with this quotient restriction without
supplying its actual action on these representatives. -/
theorem restrictClassAt_unique (q : Total F) (p : ℤ)
    (f : WalkHH M p → WalkHH L p)
    (h : ∀ c : Cycle M (p+1), f (classAt (p:=p) c) = classAt (p:=p) (Cycle.restrict q c)) :
    f = restrictClassAt q p := by
  funext z
  refine Quotient.inductionOn z ?_
  intro c
  exact h c

#print axioms classAt_eq
#print axioms restrictClassAt_classAt
#print axioms restrictClassAt_unique
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
