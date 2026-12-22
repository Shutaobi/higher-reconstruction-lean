import HigherReconstruction.HRFormsMCModel
import HigherReconstruction.HRFormsHorizons

/-! The actual completed Ω₁ Maurer–Cartan point is determined by the
two literal curvature rows; the two endpoint maps are the original
order-preserving pullbacks. This is the equations-side one-simplex
model, not the polynomial-interval identification, Kan lifting,
or a reverse of the formality map. -/

noncomputable section
namespace HigherReconstruction.HRForms.Ops
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex (locus)
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

def actualEdgeRows31 (a : A.Zero 1) : Prop :=
    (A.horizontal a 0 + (2:k)⁻¹ • A.term a 0 0 = 0) ∧
      (A.horizontal a 1 + A.vertical a 1 +
          (2:k)⁻¹ • (A.term a 1 0 + A.term a 1 1) = 0)

theorem actualEdgeRows_iff31 (a : A.Zero 1) : A.MC a ↔ A.actualEdgeRows31 a := by
  have h₀ : A.curv a 0 = A.horizontal a 0 + (2:k)⁻¹ • A.term a 0 0 := by
    have hs : (∑ i : Fin (0+1), A.term a 0 i) = A.term a 0 0 :=
      Fin.sum_univ_one (fun i : Fin 1 => A.term a 0 i)
    simp only [curv,vertical,add_zero]
    rw [hs]
  have h₁ : A.curv a 1 =
      A.horizontal a 1 + A.vertical a 1 + (2:k)⁻¹ • (A.term a 1 0+A.term a 1 1) := by
    have hs : (∑ i : Fin (1+1), A.term a 1 i) = A.term a 1 0 + A.term a 1 1 :=
      Fin.sum_univ_two (fun i : Fin 2 => A.term a 1 i)
    rw [curv,hs]
  rw [A.finite_iff]
  constructor
  · intro h
    exact ⟨h₀.symm.trans (h 0),h₁.symm.trans (h 1)⟩
  · intro h i
    fin_cases i
    · exact h₀.trans h.1
    · exact h₁.trans h.2

def actualEdgeByRows31 (x y : (locus A).obj 0) : Type :=
  {a : A.Zero 1 // A.actualEdgeRows31 a ∧
    A.restrict (fun _ : Fin 1 => (1 : Fin 2)) a = x.val ∧
    A.restrict (fun _ : Fin 1 => (0 : Fin 2)) a = y.val}

def actualEdgeByRows_equiv31 (x y : (locus A).obj 0) :
    (locus A).Arc x y ≃ A.actualEdgeByRows31 x y where
  toFun a := ⟨a.val.val,(A.actualEdgeRows_iff31 _).1 a.val.property,
    congrArg Subtype.val a.property.1,congrArg Subtype.val a.property.2⟩
  invFun a := ⟨⟨a.val,(A.actualEdgeRows_iff31 _).2 a.property.1⟩,
    Subtype.ext a.property.2.1,Subtype.ext a.property.2.2⟩
  left_inv a := Subtype.ext (Subtype.ext (rfl : a.val.val = a.val.val))
  right_inv a := Subtype.ext (rfl : a.val = a.val)

#print axioms actualEdgeRows_iff31
#print axioms actualEdgeByRows_equiv31
end HigherReconstruction.HRForms.Ops
end
