import HigherReconstruction.HRMarkedCFActualTauArc31

/-! A list of literal arcs in the original prescribed row order carries
the genuine alternating tensor action. This includes the original
codimension-one parent, whose edge count is one less than a top Graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b m : ℕ}

def cfActualTauArcWord31 (o : Weight.Labels I) (D : Vertex b m → ℤ) :
    List (Arc b m) → Module.End k (Space k I b m)
  | [] => LinearMap.id
  | a::l => ∑ r : Option I,
      (cfActualTauArcWord31 o (cfActualTauArcAdvance31 D a r) l).comp
        (cfActualTauArc31 o D a r)

omit [CharZero k] in
theorem cfActualTauArcWord_onSlots31 (o : Weight.Labels I) (G : Graph b m)
    (D : Vertex b m → ℤ) (xs : List (Slot b m)) :
    cfActualTauArcWord31 (k:=k) o D (xs.map (fun e => (G.src e,G.dst e))) = iterate (k:=k) o G D xs := by
  induction xs generalizing D with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,cfActualTauArcWord31,iterate,cfActualTauArcAdvance_onSlot31,cfActualTauArc_onSlot31]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    exact congrArg (fun H : Module.End k (Space k I b m) => H.comp (tauOne o G D a r))
      (ih (advance G D a r))

def cfActualTauArcFixed31 (o : Weight.Labels I) (D : Vertex b m → ℤ) :
    (xs : List (Arc b m)) → (Fin xs.length → Option I) → Module.End k (Space k I b m)
  | [], _ => LinearMap.id
  | a::l, c =>
    let r := c (0 : Fin (l.length+1))
    (cfActualTauArcFixed31 o (cfActualTauArcAdvance31 D a r) l (fun i => c i.succ)).comp
      (cfActualTauArc31 o D a r)

omit [CharZero k] in
theorem cfActualTauArcWord_colourSum31 (o : Weight.Labels I) (D : Vertex b m → ℤ)
    (xs : List (Arc b m)) :
    cfActualTauArcWord31 (k:=k) o D xs = ∑ c, cfActualTauArcFixed31 (k:=k) o D xs c := by
  induction xs generalizing D with
  | nil => simp [cfActualTauArcWord31,cfActualTauArcFixed31]
  | cons a l ih =>
    let E := Fin.consEquiv (n:=l.length) (fun _ => Option I)
    refine Eq.trans ?_ (Equiv.sum_comp E (cfActualTauArcFixed31 (k:=k) o D (a::l)))
    rw [Fintype.sum_prod_type,cfActualTauArcWord31]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [ih]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [cfActualTauArcFixed31,E,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,
      LinearMap.comp_apply]

#print axioms cfActualTauArcWord_onSlots31
#print axioms cfActualTauArcWord_colourSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
