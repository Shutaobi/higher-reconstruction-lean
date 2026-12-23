import HigherReconstruction.PeifferWindowAdjoin
import HigherReconstruction.PeifferBarEdges
import HigherReconstruction.PeifferBarRecover

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarVariation HHBarMap HHArityCone HHPrimitive
open HHBarMap.DGSide PeifferLinear PeifferBridge TwoTerm
universe u
variable {k : Type u} [Field k]

/-- An actual boundary in the square-zero two-term DG algebra has zero
odd coordinate. This also works without choosing a representative of a class. -/
private theorem physicalSnd_of_same_class53 {A Λ D : Type u} [Ring A] [Algebra k A]
    [Ring Λ] [Algebra k Λ] [AddCommGroup D] [Module k D] [Nontrivial A]
    (X : Extension k A Λ D) {i : ℤ}
    (v w : At.cycles (Kernel.algebra X).weight (Kernel.algebra X).dQ i)
    (h : (At.boundaries (Kernel.algebra X).weight (Kernel.algebra X).dQ i).mkQ v =
      (At.boundaries (Kernel.algebra X).weight (Kernel.algebra X).dQ i).mkQ w) :
    (unwrap X v.val).2 = (unwrap X w.val).2 := by
  have z : (At.boundaries (Kernel.algebra X).weight (Kernel.algebra X).dQ i).mkQ (v-w) = 0 :=
    (map_sub _ v w).trans (sub_eq_zero.mpr h)
  obtain ⟨r,_,hr⟩ := (At.zero_iff (v-w)).mp z
  have hd : (unwrap X ((Kernel.algebra X).dQ r)).2 = 0 :=
    congrArg (fun z : Λ × D => z.2) (side_d X (Kernel.original X) r)
  exact sub_eq_zero.mp ((congrArg (fun z : Total X => (unwrap X z).2) hr).symm.trans hd)

set_option maxHeartbeats 800000 in
/-- Evaluate the actual unary Taylor morphism at the odd top before specializing to the balanced model. -/
private theorem physicalOddFirstVal53 {A Λ D M C : Type u} [Ring A] [Algebra k A]
    [Ring Λ] [Algebra k Λ] [AddCommGroup D] [Module k D] [Nontrivial A]
    [AddCommGroup M] [Module k M] [CommRing C] [Module C M] [SMulCommClass C k M]
    (X : Extension k A Λ D) {P : Chart k A M}
    {a : FixedPhi.Actions k C A M} {m : a.cycles}
    (t : Transition (source P a m) (Kernel.qModel X)) (b : M) :
    unwrap X (COS.unaryLift (COS.taylor (Kernel.algebra X) t) (isMinimal P a m)
      (-2) (Fixed.oddTop P b)).val = Decode.first P (Kernel.original X) t.f (0,b) := by
  let v := P.ev.symm (0,b)
  change unwrap X ((Kernel.algebra X).taylorQ t (letter v)) = _
  exact (congrArg (unwrap X) (COS.taylor_letter (Kernel.algebra X) t v)).trans
    ((unwrap X).apply_symm_apply ((Kernel.original X).ev (unary t.f v)))

variable {Λ M C : Type u} [Ring Λ] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [CommRing C] [Module C M] [SMulCommClass C k M]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  {P : Chart k W.words.fragment.H0 M}
  {a : FixedPhi.Actions k C W.words.fragment.H0 M} {m : a.cycles}
  {s : (balanced W).Choice} (p : Coefficients (balanced W) s a)
  (t : Transition (source P a m) (Kernel.qModel (balanced W)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 6500 in
/-- Here t presents a two-term minimal algebra directly, not a truncation of
a supplied full minimal model. Its ordinary H⁻¹ read in the original
window, rather than any equation on m₃ or K, supplies the marked odd label. -/
theorem originalFirstWindowOddLabel_of_actualH53
    (read : ∀ b : M, (wordsEdge W).equiv ((-2:ℤ)+1)
      (Fixed.oddClass (Kernel.algebra (balanced W)) t b) =
        windowHminus W (p.e.symm b)) : Decode.OddLabel t p := by
  intro b
  let X := balanced W
  let z := COS.unaryLift (COS.taylor (Kernel.algebra X) t) (isMinimal P a m) (-2)
    (Fixed.oddTop P b)
  let z' := Edges.representative X (p.e.symm b)
  have hc : (At.boundaries (Kernel.algebra X).weight (Kernel.algebra X).dQ ((-2:ℤ)+1)).mkQ z =
      (At.boundaries (Kernel.algebra X).weight (Kernel.algebra X).dQ ((-2:ℤ)+1)).mkQ z' :=
    ((wordsEdge W).equiv ((-2:ℤ)+1)).injective
      ((read b).trans (wordsEdge_odd W (p.e.symm b)).symm)
  have hz : unwrap X z.val = Decode.first P (Kernel.original X) t.f (0,b) :=
    physicalOddFirstVal53 X t b
  change (Decode.first P (Kernel.original X) t.f (0,b)).2 = (p.e.symm b).val
  calc
    _ = (unwrap X z.val).2 := congrArg (fun q : Λ × _ => q.2) hz.symm
    _ = (unwrap X z'.val).2 := physicalSnd_of_same_class53 X z z' hc
    _ = _ := congrArg (fun q : Λ × _ => q.2) (Edges.representative_val X (p.e.symm b))

/-- All allowed real first-window presentations with these cohomology marks
give the same class, with the actual paper suspension sign. -/
theorem originalFirstWindowKappa_of_actualH53
    (read : ∀ b : M, (wordsEdge W).equiv ((-2:ℤ)+1)
      (Fixed.oddClass (Kernel.algebra (balanced W)) t b) =
        windowHminus W (p.e.symm b)) (c : (balanced W).Choice) :
    a.kappa m = -a.kappa (p.cycle c) :=
  Decode.kappa t p (originalFirstWindowOddLabel_of_actualH53 W p t read) c

#print axioms originalFirstWindowOddLabel_of_actualH53
#print axioms originalFirstWindowKappa_of_actualH53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end
