import HigherReconstruction.HHPeriodRefine

/-!
# §4.1: comparing every morphism out of Q in the Verdier quotient

Surjectivity uses a lifted right arrow after composing with a sufficiently
deep fixed power. Injectivity kills the refined right arrow by eventual
injectivity on the original perfect category. Neither proof uses a
localization formula for morphisms in the target.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}

namespace Lift
variable (η : Lift q F Q) (h : F.Tail Q) (d : Factors q F G)
include η h d

theorem faithful (v : RoofCalculus q (C.Bounded Q)) (Y : O) (i : ℤ) :
    Function.Injective (G.atDeg Q Y i) := by
  obtain ⟨N,t⟩ := h.pairs Q Y
  apply (inj_iff _).mpr
  intro a ha
  have z : G.map a.val = 0 := congrArg Subtype.val ha
  obtain ⟨n,_,hn,b,hb,e⟩ := η.refine_any v a.property N
  have bz : F.map b = 0 := by
    rw [← d b,← e,G.mul]
    exact (congrArg (D.mul (G.map (η.quot.pow n).hom)) z).trans (D.mul_zero _)
  have ez := F.faithful_at (t _ hn).injective hb bz
  apply Subtype.ext
  exact (η.quot.pow n).cancel_zero (e.trans (by rw [ez,map_zero]))

theorem full (Y : O) (i : ℤ) : Function.Surjective (G.atDeg Q Y i) := by
  obtain ⟨N,t⟩ := h.pairs Q Y
  intro a
  obtain ⟨n,_,hn⟩ := arbitrarily_negative η.neg (N-i)
  have u := (t ((n:ℤ)*η.s+i) (by omega)).surjective
  obtain ⟨b,hb,e⟩ := F.full_at u (D.mul_mem (η.image.pow n).grade a.property)
  let x := V.mul (η.quot.pow n).inv (q.map b)
  have hx : x ∈ V.W Q Y i :=
    V.mul_mem' (η.quot.pow n).cog (q.grade hb) (by omega)
  have ex : V.mul (η.quot.pow n).hom x = q.map b := by
    unfold x
    rw [← V.assoc,(η.quot.pow n).left,V.one_mul]
  refine ⟨⟨x,hx⟩, Subtype.ext ?_⟩
  change G.map x = a.val
  apply (η.image.pow n).cancel
  rw [← e,η.fpow,← d (C.pow η.a n),← η.qpow]
  exact (G.mul _ _).symm.trans ((congrArg G.map ex).trans (d b))

theorem compare (v : RoofCalculus q (C.Bounded Q)) (Y : O) (i : ℤ) :
    Function.Bijective (G.atDeg Q Y i) :=
  ⟨η.faithful h d v Y i,η.full h d Y i⟩

end Lift

namespace Functor.Tail
variable (h : F.Tail Q)
include h

theorem quotient_ff (v : RoofCalculus q (C.Bounded Q))
    (cones : C.Cones) (sh : C.Shifts) (d : Factors q F G) (X Y : O) (i : ℤ) :
    Function.Bijective (G.atDeg X Y i) := by
  obtain ⟨η⟩ := h.lift v cones sh
  have c : G.Comparison true Q Y := Range.everywhere.mpr (η.compare h d v Y)
  have e : G.Comparison true X Y :=
    h.source _ (q.preimage (G.source_thick true Y)) c X
  exact Range.everywhere.mp e i

end Functor.Tail
end Cat

end HigherReconstruction.Periodic
