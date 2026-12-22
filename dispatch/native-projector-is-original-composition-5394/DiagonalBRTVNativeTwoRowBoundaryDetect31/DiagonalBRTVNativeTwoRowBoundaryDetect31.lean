import HigherReconstruction.DiagonalBRTVTest

/-! Detect a genuine two-row boundary with commuting chain maps,
rather than asking for a contravariant triangle as an input.
First choose the primitive in the top row, lift the discrepancy
in its prescribed image as a cycle, then detect in the bottom row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower
universe u v
variable {k : Type u} [Field k] {A B C D : Cochain.{u,v} k}
  (f : Chain A B) (g : Chain C D) (P : Chain A C) (Q : Chain B D)

theorem actualNativeTwoRowBoundaryDetect31 (hP : Quasi P) (hQ : Quasi Q)
    (comm : ∀ (n : ℤ) (x : A.X n), Q.app n (f.app n x) = g.app n (P.app n x))
    (n : ℤ) (a : A.X (n+1+1)) (b : B.X (n+1))
    (c : C.X (n+1)) (d : D.X n)
    (ha : A.d (n+1+1) a = 0)
    (hb : B.d (n+1) b = f.app (n+1+1) a)
    (hc : P.app (n+1+1) a = C.d (n+1) c)
    (hd : Q.app (n+1) b = D.d n d + g.app (n+1) c) :
    ∃ a' : A.X (n+1), A.d (n+1) a' = a ∧
      ∃ b' : B.X n, B.d n b' + f.app (n+1) a' = b := by
  obtain ⟨u,hu⟩ := hP.detect (n+1) a ha ⟨c,hc.symm⟩
  have hz : C.d (n+1) (c - P.app (n+1) u) = 0 := by
    rw [map_sub,P.comm,hu,← hc,sub_self]
  obtain ⟨v,hv,w,hw⟩ := hP.lift n (c-P.app (n+1) u) hz
  let α : A.X (n+1) := u+v
  have hα : A.d (n+1) α = a := by
    change A.d (n+1) (u+v) = a
    rw [map_add,hu,hv,add_zero]
  have hαimage : c - P.app (n+1) α = C.d n w := by
    change c - P.app (n+1) (u+v) = C.d n w
    calc
      _ = (c-P.app (n+1) u)-P.app (n+1) v := by rw [map_add]; abel
      _ = _ := by rw [← hw]; abel
  let e : B.X (n+1) := b - f.app (n+1) α
  have he : B.d (n+1) e = 0 := by
    change B.d (n+1) (b-f.app (n+1) α) = 0
    rw [map_sub,f.comm,hα,hb,sub_self]
  have hh : Q.app (n+1) e = D.d n (d+g.app n w) := by
    calc
      _ = Q.app (n+1) b-Q.app (n+1) (f.app (n+1) α) :=
        map_sub (Q.app (n+1)) b (f.app (n+1) α)
      _ = (D.d n d+g.app (n+1) c)-g.app (n+1) (P.app (n+1) α) := by rw [hd,comm]
      _ = D.d n d+g.app (n+1) (c-P.app (n+1) α) := by rw [map_sub]; abel
      _ = _ := by rw [hαimage,map_add,g.comm]
  obtain ⟨β,hβ⟩ := hQ.detect n e he ⟨d+g.app n w,hh.symm⟩
  refine ⟨α,hα,β,?_⟩
  calc
    B.d n β + f.app (n+1) α = e + f.app (n+1) α := by rw [hβ]
    _ = b := sub_add_cancel _ _

#print axioms actualNativeTwoRowBoundaryDetect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
