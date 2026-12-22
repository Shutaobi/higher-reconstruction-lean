import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceCore

/-!
# The first-index cosimplicial law on literal stalk words

None of the individual faces is treated as a normalized cochain.
The first-index law uses target associativity, the exact tail of
the original recursive merge, and commutation with the actual
terminal source action.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M : Coh R) {N : Coh R}

theorem front_adjacent (n t : ℕ) (F : WordFun k M N n t) (i : Fin n)
    (w : Fin (n + 2) → R) (x : stage k M 0) :
    front k M (n + 1) t (adjacent k M n t F i) w x =
      adjacent k M (n + 1) t (front k M n t F) i.succ w x := by
  have hm : GenericRaw.merge (n + 1) i.succ w =
      Fin.cons (w 0) (GenericRaw.merge n i (Fin.tail w)) := rfl
  simp only [front, adjacent, hm, Fin.cons_zero, Fin.tail_cons]

/-- The outer successor face after applying the first face is the
first outer face after the preceding inner face. This is all
positive outer indices, including the actual back action. -/
theorem first_law (n t : ℕ) (F : WordFun k M N n t) (i : Fin (n + 2))
    (w : Fin (n + 2) → R) (x : stage k M 0) :
    face k M (n + 1) t (face k M n t F 0) i.succ w x =
      face k M (n + 1) t (face k M n t F i) 0 w x := by
  cases i using Fin.cases with
  | zero =>
      change face k M (n + 1) t (face k M n t F 0) (0 : Fin (n + 1)).castSucc.succ w x =
        face k M (n + 1) t (face k M n t F 0) 0 w x
      simpa only [face_zero, face_adjacent] using (front_front k M n t F w x).symm
  | succ j =>
      cases j using Fin.lastCases with
      | last =>
          change face k M (n + 1) t (face k M n t F 0) (Fin.last (n + 1)).succ w x =
            face k M (n + 1) t (face k M n t F (Fin.last n).succ) 0 w x
          simpa only [face_zero, face_back] using (front_back k M n t F w x).symm
      | cast j =>
          change face k M (n + 1) t (face k M n t F 0) j.succ.castSucc.succ w x =
            face k M (n + 1) t (face k M n t F j.castSucc.succ) 0 w x
          simpa only [face_zero, face_adjacent] using (front_adjacent k M n t F j w x).symm

#print axioms front_adjacent
#print axioms first_law

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore
end
