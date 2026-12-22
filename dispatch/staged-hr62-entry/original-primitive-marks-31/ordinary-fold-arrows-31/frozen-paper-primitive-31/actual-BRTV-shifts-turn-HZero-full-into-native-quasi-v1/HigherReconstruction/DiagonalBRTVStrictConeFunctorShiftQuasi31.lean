import HigherReconstruction.DiagonalBRTVStrictConeFunctorHGradedOps31
import HigherReconstruction.DiagonalBRTVTableShiftPostClassEquiv31

/-! A strict dg functor with shifts in its source is quasi-fully
faithful if its H⁰ map is fully faithful. The needed target shifts are
the images of the source witnesses under the same actual graded map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (onH)
open DiagonalTower (Quasi)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {G : S → T}
variable (f : StrictConeFunctor31 L M G)

theorem StrictConeFunctor31.onHBij_of_shifts31 (hS : L.Shifts)
    (h0 : ∀ A B, Function.Bijective (onH (f.map A B) 0)) (A B : S) (n : ℤ) :
    Function.Bijective (onH (f.map A B) n) := by
  obtain ⟨V,a,b,ha,hb⟩ := hS B n
  let a' : M.Hom (G V) (G B) n := onH (f.map V B) n a
  let b' : M.Hom (G B) (G V) (-n) := onH (f.map B V) (-n) b
  have ha' : M.comp (neg_add_cancel n) b' a' = M.ident (G V) :=
    (f.onHComp31 (neg_add_cancel n) b a).symm.trans
      ((congrArg (onH (f.map V V) 0) ha).trans (f.onHUnit31 V))
  have hb' : M.comp (add_neg_cancel n) a' b' = M.ident (G B) :=
    (f.onHComp31 (add_neg_cancel n) a b).symm.trans
      ((congrArg (onH (f.map B B) 0) hb).trans (f.onHUnit31 B))
  let E := L.shiftPostClassEquiv31 (A:=A) a b ha hb
  let E' := M.shiftPostClassEquiv31 (A:=G A) a' b' ha' hb'
  have hc (x : L.Hom A V 0) : onH (f.map A B) n (E x) = E' (onH (f.map A V) 0 x) :=
    f.onHComp31 (add_zero n) a x
  have hbij : Function.Bijective (fun x : L.Hom A B n => E' (onH (f.map A V) 0 (E.symm x))) :=
    E'.bijective.comp ((h0 A V).comp E.symm.bijective)
  have he : (fun x : L.Hom A B n => E' (onH (f.map A V) 0 (E.symm x))) =
      (onH (f.map A B) n : L.Hom A B n → M.Hom (G A) (G B) n) := by
    funext x
    exact (hc (E.symm x)).symm.trans (congrArg (onH (f.map A B) n) (E.apply_symm_apply x))
  rw [he] at hbij
  exact hbij

theorem StrictConeFunctor31.quasi_of_shifts_and_HZero31 (hS : L.Shifts)
    (h0 : ∀ A B, Function.Bijective (onH (f.map A B) 0)) (A B : S) : Quasi (f.map A B) :=
  quasi_of_bij (f.map A B) (f.onHBij_of_shifts31 hS h0 A B)

#print axioms StrictConeFunctor31.onHBij_of_shifts31
#print axioms StrictConeFunctor31.quasi_of_shifts_and_HZero31
end HigherReconstruction.PointRecovery.Morita.Table
end
