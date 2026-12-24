import HigherReconstruction.PaperJoins.Sec031OriginalCompletedOddCFSevenDefectDetectedByAllNativeSourceAtoms
import HigherReconstruction.PaperJoins.Sec031OriginalSourcePairSumUsesOnlyPredecessorArity
import HigherReconstruction.PaperJoins.Sec031OriginalMixedOddShiftedPreDifferentialAndAllProperShuffles
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow Finset
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {P : Palette k I} {n W : ℕ}

omit [Fintype I] [DecidableEq I] in
private theorem true_degree_of_completed_atom_block31 (X:Fin n→Weight.Key I)
    (s:Finset (Fin n)) :
    Probe.output (fun i=>Grid.deg (X i)) s = Grid.index (Grid.sublist X s) := by
  rw [Probe.output,Grid.index,Grid.sublist,List.map_map,Probe.order_sum]
  rfl


/-- In a complete uncurved L-infinity morphism the empty input is zero, whereas R[] in
the augmented CF(7) is the multiplication. On positive inputs re-inserting this zero only
on the two extremal choices produces d+the proper cuts, without counting d twice. -/
theorem completed_arity_lift_on_each_actual_grid_block31
    (hw:1<W) (R S:Grid.Table P) (g:Grid.Certified W R) (F:ℕ→Module.End k (Arrays P))
    (r:∀l:List (Weight.Key I),l≠[]→F l.length (R l)=S l)
    (X:Fin n→Weight.Key I) (good:∀i,1≤Weight.wt W (X i)) (s:Finset (Fin n)) :
    F s.card ((Grid.series hw g).U (PolyComparison.Flow.part (fun i=>Grid.atom k (X i)) s)) =
      if s=∅ then 0 else S (Grid.sublist X s) := by
  rw [Grid.sub_part]
  split
  next e =>
    subst s
    rw [Stokes.sublist_empty]
    change F _ ((Grid.series hw g).U [])=0
    rw [(Grid.series hw g).zero,map_zero]
  next e =>
    rw [Grid.recover hw g (Grid.sub_good good s),←Stokes.sublist_card X s]
    exact r _ (fun b=>e ((Stokes.sublist_nil X s).mp b))

/-- Exact identification of the complete defect on the *same* original PBW tuple.
All cells, true bracket signs and both positive augmentation conventions are accounted for. -/
theorem original_complete_odd_defect_on_admissible_keys31
    (hw:1<W) (R S:Grid.Table P) (g:Grid.Certified W R) (F:ℕ→Module.End k (Arrays P))
    (r:∀l:List (Weight.Key I),l≠[]→F l.length (R l)=S l)
    (o:Weight.Labels I) (hn:0<n) (X:Fin n→Weight.Key I) (good:∀i,1≤Weight.wt W (X i)) :
    actualCompletedFixedDefect31 F (Grid.series hw g) o (fun i=>Grid.deg (X i))
      (fun i=>Cut.keyAtom (X i) (1:k)) =
      (dAt P .odd (Grid.index (List.ofFn X)) (S (List.ofFn X))+
        genuineOddProperShiftedFaces31 P S X)-Stokes.source S o X := by
  classical
  let p:=fun i=>Grid.deg (X i)
  let x:=fun i=>Cut.keyAtom (X i) (1:k)
  let a:=fun i=>Grid.atom k (X i)
  let T:=Grid.series hw g
  have ne:(univ:Finset (Fin n))≠∅:=by
    intro e
    have h := mem_univ (⟨0,hn⟩:Fin n)
    rw [e] at h
    exact notMem_empty _ h
  have one (s:Finset (Fin n)) := completed_arity_lift_on_each_actual_grid_block31 hw R S g F r X good s
  have t:=one univ
  rw [if_neg ne,Probe.all_part,Stokes.sublist_full,card_univ,Fintype.card_fin] at t
  have d:=true_degree_of_completed_atom_block31 X (univ:Finset (Fin n))
  rw [Stokes.sublist_full] at d
  have hpre : F (n-1) (∑s:Finset (Fin n),koszul a s • T.incoming o (PolyComparison.Flow.part a s) (PolyComparison.Flow.part a sᶜ))=
      Stokes.source S o X :=
    (congrArg (F (n-1)) (original_typed_total_incoming_source31 hw R g o X good)).trans
      (all_original_two_source_cuts_under_their_correct_arity_lift31 F R S o r X)
  have block (s:Finset (Fin n)) : F s.card (T.U (PolyComparison.Flow.part a s)) =
      if s=∅ then 0 else S (Grid.sublist X s) := one s
  have degs (s:Finset (Fin n)) : Probe.output p s=Grid.index (Grid.sublist X s) :=
    true_degree_of_completed_atom_block31 X s
  have zleft (i j:ℤ) (u:Arrays P) : br P .fixed i j 0 u=0 := by
    rw [br,←bracketL_eval,map_zero,LinearMap.zero_apply]
  have zright (i j:ℤ) (u:Arrays P) : br P .fixed i j u 0=0 := by
    rw [br,←bracketL_eval,map_zero]
  have post : (2:k)⁻¹ • (∑s:Finset (Fin n),koszul a s • actualLiftedFixedPostBlock31 F T p x s)=
      genuineOddProperShiftedFaces31 P S X := by
    unfold genuineOddProperShiftedFaces31
    apply congrArg ((2:k)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro s _
    change koszul a s • (Weight.χ k (Probe.output p s-1) •
       br P .fixed (Probe.output p s) (Probe.output p sᶜ)
          (F s.card (T.U (PolyComparison.Flow.part a s)))
          (F (sᶜ).card (T.U (PolyComparison.Flow.part a sᶜ))))=_
    rw [block s,block sᶜ,degs s,degs sᶜ]
    by_cases l:s=∅
    · rw [if_pos l,if_pos (Or.inl l),zleft,smul_zero,smul_zero]
    by_cases v:s=univ
    · have z : sᶜ=(∅:Finset (Fin n)):=by rw [v,compl_univ]
      rw [if_neg l,if_pos z,if_pos (Or.inr v),zright,smul_zero,smul_zero]
    have rv:sᶜ≠(∅:Finset (Fin n)):=by
      intro e
      have a:=congrArg (fun b:Finset (Fin n)=>bᶜ) e
      simp only [compl_compl,compl_empty] at a
      exact v a
    rw [if_neg l,if_neg rv,if_neg (not_or.mpr ⟨l,v⟩)]
    rfl
  have df : Probe.output p univ=Grid.index (List.ofFn X):=d
  have tf : F n (T.U (List.ofFn a))=S (List.ofFn X):=t
  change (dAt P .fixed (Probe.output p univ) (F n (T.U (List.ofFn a)))+
     (2:k)⁻¹ • (∑s:Finset (Fin n),koszul a s • actualLiftedFixedPostBlock31 F T p x s))-
     F (n-1) (∑s:Finset (Fin n),koszul a s • T.incoming o (PolyComparison.Flow.part a s) (PolyComparison.Flow.part a sᶜ))=_
  simp only [df,tf,post,hpre]
  rfl

#print axioms completed_arity_lift_on_each_actual_grid_block31
#print axioms original_complete_odd_defect_on_admissible_keys31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
