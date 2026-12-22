import HigherReconstruction.HHAngularGraphGround

/-! Cattaneo–Felder A.8, printed p. 27, writes source minus target in
both argument factors. The actual selected implementation has target
minus source. Simultaneously reversing both vectors leaves darg
unchanged, so there is no hidden minus sign in the determinant. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

universe z
variable {K : Type z} [Field K] {b m : ℕ}

theorem printedCF_dArg_neg31 (z h : K × K) : dArg (-z) (-h) = dArg z h := by
  obtain ⟨x,y⟩ := z
  obtain ⟨u,v⟩ := h
  change ((-x)*(-v) - (-y)*(-u)) / ((-x)*(-x) + (-y)*(-y)) =
    (x*v-y*u) / (x*x+y*y)
  simp only [neg_mul_neg]

def printedCFAngleForm31 (x h : Chart K b m) (i : Fin (b+1)) (t : Vertex b m) : K :=
  dArg (aerial x i - point x t) (speed h i - tangent h t) -
    dArg (bar (aerial x i) - point x t) (bar (speed h i) - tangent h t)

theorem printedCFAngleForm_eq31 (x h : Chart K b m) (i : Fin (b+1)) (t : Vertex b m) :
    printedCFAngleForm31 x h i t = form x h i t := by
  rw [printedCFAngleForm31,form,
    ← neg_sub (point x t) (aerial x i), ← neg_sub (tangent h t) (speed h i),
    ← neg_sub (point x t) (bar (aerial x i)), ← neg_sub (tangent h t) (bar (speed h i))]
  simp only [printedCF_dArg_neg31]

theorem printedCFAngleRows_eq31 (G : Graph b m) (x : Chart K b m) :
    Matrix.of (fun e j => printedCFAngleForm31 x (Pi.single j 1) (G.src e) (G.dst e)) =
      G.rows x := by
  ext e j
  exact printedCFAngleForm_eq31 x (Pi.single j 1) (G.src e) (G.dst e)

#print axioms printedCF_dArg_neg31
#print axioms printedCFAngleForm_eq31
#print axioms printedCFAngleRows_eq31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
