import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundMixedCoeff

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

def slot : Fin 3 → Slot 1 1 := ![.inl (0,false), .inl (0,true), .inr 0]

def slots : Fin 3 ≃ Slot 1 1 :=
  Equiv.ofBijective slot (by
    constructor
    · change ∀ i j : Fin 3, slot i = slot j → i = j
      decide
    · change ∀ e : Slot 1 1, ∃ i : Fin 3, slot i = e
      decide)

def rowSource (back : Bool) : Fin 3 → Fin 2 :=
  ![if back then 1 else 0, 0, 1]

def rowTarget (back : Bool) : Fin 3 → Vertex 1 1 :=
  ![.inl (if back then 0 else 1), .inr 0, .inr 0]

private theorem properIdx (back : Bool) :
    ∀ i, rowTarget back i ≠ .inl (rowSource back i) := by
  cases back <;> decide

private theorem simpleIdx (back : Bool) :
    Function.Injective (fun i => (rowSource back i, rowTarget back i)) := by
  change ∀ i j : Fin 3,
    (rowSource back i, rowTarget back i) = (rowSource back j, rowTarget back j) → i = j
  cases back <;> decide

/-- false gives (a,c,d), true gives (b,c,d), in that literal edge order. -/
def actualGraph (back : Bool) : Graph 1 1 where
  src e := rowSource back (slots.symm e)
  dst e := rowTarget back (slots.symm e)
  proper e := properIdx back (slots.symm e)
  simple := (simpleIdx back).comp slots.symm.injective

theorem actual_edge_numbering (back : Bool) (i : Fin 3) :
    ((actualGraph back).src (slots i), (actualGraph back).dst (slots i)) =
      (rowSource back i, rowTarget back i) := by
  simp only [actualGraph, Equiv.symm_apply_apply]

theorem actual_row_entry (back : Bool) (q : Chart ℝ 1 1) (i j : Fin 3) :
    ((actualGraph back).rows q).submatrix slots slots i j =
      form q (Pi.single (slots j) 1) (rowSource back i) (rowTarget back i) := by
  change form q (Pi.single (slots j) 1)
    (rowSource back (slots.symm (slots i))) (rowTarget back (slots.symm (slots i))) = _
  rw [Equiv.symm_apply_apply]

#print axioms actual_edge_numbering
#print axioms actual_row_entry
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
