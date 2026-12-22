import HigherReconstruction.DiagonalWalkRecursion

/-! Two original following faces cancel at the same binary slot.
The actual tail is exhibited as a nonempty native word, and
only the one collapsed-product cochain value is compared. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d b₀ : S} {p q r s n : ℤ}

theorem following_cons_degree31 (b : (L.hom b₀ d).X q) (U : Table.Walk L x b₀)
    {J : Table.Walk L x d} (h : .cons b U=J) : J.deg=q-1+U.deg :=
  (congrArg (fun w : Table.Walk L x d => w.deg) h).symm.trans (deg_cons b U)

private theorem following_signedPrefix_signPair31 {B : Type v} [AddCommGroup B]
    (l t : ℤ) (b : B) :
    twist l (twist t b) + twist (t+1) (twist l b) = 0 := by
  rw [twist_succ t]
  by_cases hl : l % 2 = 0 <;> by_cases ht : t % 2 = 0 <;> simp [twist,hl,ht]

theorem following_signedPrefix_cancel_of_cons31 (f : TermsAt L r) (g : TermsAt L s)
    (V W : Table.Walk L y z) (a : (L.hom d y).X p) (J : Table.Walk L x d)
    (b : (L.hom b₀ d).X q) (U : Table.Walk L x b₀) (t : ℤ)
    (e : V.deg+s=W.deg+r) (hJ : .cons b U=J) (h : V.deg+(p-1+J.deg)+s+1=n)
    (hread :
      Slot g V U (p:=p+q) (n:=n) (by
          have hd := following_cons_degree31 b U hJ
          omega) (L.m rfl a b) =
        twist t (Slot f W U (p:=p+q) (n:=n) (by
          have hd := following_cons_degree31 b U hJ
          omega) (L.m rfl a b))) :
    following (p:=p) (n:=n) g V a J h +
      twist (t+1) (following (p:=p) (n:=n) f W a J (by omega)) = 0 := by
  subst J
  have hd := deg_cons b U
  let z₀ : (L.hom x z).X n := Slot f W U (p:=p+q) (by omega) (L.m rfl a b)
  have he : V.deg+s+(p-1)=W.deg+r+(p-1) := congrArg (fun i : ℤ => i+(p-1)) e
  have hV : following (p:=p) (n:=n) g V a (.cons b U) h =
      twist (W.deg+r+(p-1)) (twist t z₀) :=
    congrArg₂ (fun i (z₁ : (L.hom x z).X n) => twist i z₁) he hread
  have hW₀ : W.deg+(p-1+(q-1+U.deg))+r+1=n := by omega
  have hW : following (p:=p) (n:=n) f W a (.cons b U) hW₀ =
      twist (W.deg+r+(p-1)) z₀ := rfl
  rw [hV,hW]
  exact following_signedPrefix_signPair31 (W.deg+r+(p-1)) t z₀

#print axioms following_cons_degree31
#print axioms following_signedPrefix_cancel_of_cons31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
