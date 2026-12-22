import HigherReconstruction.DiagonalWalkActualHRestriction31

/-! Functoriality for two literally full dg embeddings on the entire
native Walk complex, then its genuine cohomology. Bundled proof choice
does not replace the chosen full embeddings or their class maps. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w t a
variable {k : Type u} [Field k] {S : Type w} {T : Type t} {J : Type a}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {N : Table.{u,max u v,a} k J} {F : L.Embedding M} {G : M.Embedding N}
variable {x y : S} {r : ℤ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 155000

theorem originalTotal_combine31 (h : Total F) (j : Total G) : Total (F.combine G) :=
  fun x y n => (j (F.obj x) (F.obj y) n).comp (h x y n)

theorem originalWalk_map_combine31 (w : Walk L x y) :
    (w.map F).map G=w.map (F.combine G) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      rw [map_cons,map_cons,map_cons,ih]
      rfl

theorem originalCycle_restrict_combine31 (h : Total F) (j : Total G) (c : Cycle N r) :
    Cycle.restrict h (Cycle.restrict j c)=Cycle.restrict (originalTotal_combine31 h j) c := by
  have eq : @(Cycle.restrict h (Cycle.restrict j c)).terms =
      @(Cycle.restrict (originalTotal_combine31 h j) c).terms := by
    funext x y n w e
    apply ((originalTotal_combine31 h j) x y n).injective
    have r₁ := Cycle.restrict_eq h (Cycle.restrict j c) w e
    have em : (w.map F).deg+r=n := by rw [deg_map];exact e
    have r₂ := Cycle.restrict_eq j c (w.map F) em
    have r₃ := Cycle.restrict_eq (originalTotal_combine31 h j) c w e
    have rc : c.terms ((w.map F).map G) (by rw [deg_map,deg_map];exact e) =
        c.terms (w.map (F.combine G)) (by rw [deg_map];exact e) :=
      term_congr c.terms (originalWalk_map_combine31 (F:=F) (G:=G) w)
    exact (congrArg (G.push (F.obj x) (F.obj y) n) r₁).trans (r₂.trans (rc.trans r₃.symm))
  have ext {a b : Cycle L r} (e : @a.terms = @b.terms) : a=b := by
    cases a
    cases b
    congr
  exact ext eq

theorem actualWalkPullH31_combine (h : Total F) (j : Total G) (a : H (actualWalkHochschild31 N) r) :
    actualWalkPullH31 h r (actualWalkPullH31 j r a)=
      actualWalkPullH31 (originalTotal_combine31 h j) r a := by
  obtain ⟨c,rfl⟩ := actualWalkClass31_surjective a
  rw [actualWalkPullH31_literal,actualWalkPullH31_literal,actualWalkPullH31_literal]
  exact congrArg actualWalkClass31 (originalCycle_restrict_combine31 h j c)

#print axioms originalTotal_combine31
#print axioms originalWalk_map_combine31
#print axioms originalCycle_restrict_combine31
#print axioms actualWalkPullH31_combine
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
