import HigherReconstruction.DiagonalWalkTableHomLiftOneTerms31

/-! Lowering reads the same prefix, marked letter, and suffix in
the frozen slot convention. There is no choice of a representative. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {x y z d : S} {p r n : ℤ}

theorem homLiftWalkDown_append31
    (v : Walk (liftTable L) y z) (w : Walk (liftTable L) x y) :
    homLiftWalkDown31 L (v.append w) =
      (homLiftWalkDown31 L v).append (homLiftWalkDown31 L w) := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [append_cons, homLiftWalkDown_cons31, ih]

theorem homLiftTermsUp_slot31 (f : TermsAt L r)
    (v : Walk (liftTable L) y z) (w : Walk (liftTable L) x d)
    (h : v.deg + (p - 1 + w.deg) + r = n) (a : ((liftTable L).hom d y).X p) :
    Slot (homLiftTermsUp31 L f) v w h a =
      componentEquiv (L.hom x z) n
        (Slot f (homLiftWalkDown31 L v) (homLiftWalkDown31 L w)
          (by simpa only [homLiftWalkDown_deg31] using h)
          ((componentEquiv (L.hom d y) p).symm a)) := by
  unfold Slot homLiftTermsUp31
  apply congrArg (fun b : (L.hom x z).X n => componentEquiv (L.hom x z) n b)
  apply term_congr (r:=r) (n:=n)
  rw [homLiftWalkDown_append31,homLiftWalkDown_cons31]

#print axioms homLiftWalkDown_append31
#print axioms homLiftTermsUp_slot31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
