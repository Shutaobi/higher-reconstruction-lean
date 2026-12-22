import HigherReconstruction.DiagonalAngularFaceSingletonSign
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open scoped Classical

universe z'
variable {m : ℕ} {K : Type z'} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
namespace Singleton
open Star (down graph)
open Finset
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry

def collect : (Fin m → Option I) ≃ Colour 0 m I :=
  { toFun := colour
    invFun := fun c i => c (.inr i)
    left_inv := by intro c; rfl
    right_inv := by
      intro c
      funext e
      rcases e with ⟨j,_⟩|j
      · exact Fin.elim0 j
      · rfl }

omit [Fintype I] in
theorem fibre_count (c : Fin m → Option I) (x : Option I) :
    (fibre (graph m) (colour c) 0 x).card = countColor c x := by
  classical
  let p : (fibre (graph m) (colour c) 0 x) ≃ ↥(univ.filter (fun i : Fin m => c i = x)) :=
    { toFun := fun t => ⟨down m t.val,by simpa [fibre,outgoing,graph,colour] using t.property⟩
      invFun := fun i => ⟨.inr i.val,by
        have h := (Finset.mem_filter.mp i.property).2
        simpa [fibre,outgoing,graph,colour,down] using h⟩
      left_inv := fun i => Subtype.ext ((down m).symm_apply_apply i.val)
      right_inv := fun i => Subtype.ext rfl }
  simpa only [Fintype.card_coe,countColor] using Fintype.card_congr p

theorem binds_iff (j : Weight.Key I) (c : Fin m → Option I) :
    binds (graph m) (colour c) (profile (fun _ => j)) ↔
      c ∈ Star.Occurrence.colourings j m := by
  rw [Star.Occurrence.colourings,Finset.mem_filter]
  constructor
  · intro h
    have v := h 0
    refine ⟨Finset.mem_univ _,fun i => ?_,?_⟩
    · simpa only [fibre_count] using v.1 i
    · simpa only [fibre_count] using v.2
  · rintro ⟨_,h,q⟩ i
    obtain rfl := Subsingleton.elim (α:=Fin 1) i 0
    exact ⟨fun t => by rw [fibre_count]; exact h t,by rw [fibre_count]; exact q⟩

theorem one_euler (j : Weight.Key I) (c : Fin m → Option I)
    (h : binds (graph m) (colour c) (profile (fun _ => j))) :
    ∀ i j, c i = none → c j = none → i = j := by
  intro i j u v
  exact Sum.inr.inj (h.one 0 (.inr i) (.inr j) rfl rfl u v)

theorem vertex_order : vertices 0 m = Star.vertexOrder m := by
  rw [vertices,Star.vertexOrder,List.ofFn_eq_map,List.finRange_succ]
  rfl

variable (P : Palette k I) (o : Weight.Labels I)

theorem wedge_eq (j : Weight.Key I) (c : Fin m → Option I) (w : Fin m → E P) :
    Laurent.wedge P (fun t => (arrival (graph m) t).map fun e => (flag (colour c e)).hit k)
        (vertices 0 m) (sample o (fun _ => j) w) =
       aerialInput o k j * Star.hitProduct P c w := by
  have e : arrival (graph m) = Star.inputs m :=
    Star.Occurrence.forced_inputs (G:=decorate P o (graph m) (colour c) (profile (fun _ => j))) rfl
  have f : (fun t => (arrival (graph m) t).map fun e => (flag (colour c e)).hit k) =
      (Star.decoration P c 0).flags := by
    rw [e]
    funext t
    rw [Decorated.flags]
    congr 1
    funext a
    change (flag (c (down m a))).hit k = (Star.arrow (c (down m a))).hit k
    cases c (down m a) <;> rfl
  rw [f,vertex_order]
  exact Star.wedge_at P o j w c 0

variable [LinearOrder K] (A : Star.Analytic K k)

theorem tensor_at (j : Weight.Key I) (c : Fin m → Option I) (w : Fin m → E P)
    (h : binds (graph m) (colour c) (profile (fun _ => j))) :
    Cubic.tensor P o (fun _ => j) w (A.volumes 0 m) (graph m) (colour c) =
      (((Star.Occurrence.multiplicity j:k) * (m.factorial:k)⁻¹) *
        (Weight.χ k (Cut.reorderEuler o j) *
          koszulSign k (Star.Tau.original (aero j).1 c (fun i => Taylor.internal P false (w i))))) •
        (aerialInput o k j * Star.hitProduct P c w) := by
  rw [Cubic.tensor,wedge_eq P o,A.graph_weight,h.occurrences]
  have eg : exactDegree P (fun _ : Fin 1 => j) w =
      exact (aero j).1 (fun i => Taylor.internal P false (w i)) := rfl
  have em : eulerMove o (profile (fun _ : Fin 1 => j)) = Cut.reorderEuler o j := one_sum _
  have cm : multiplicity (profile (fun _ : Fin 1 => j)) = Star.Occurrence.multiplicity j := by
    rw [multiplicity,Fin.prod_univ_one]
    rfl
  rw [eg,exact_exponent c _ _ (one_euler j c h),em,cm]
  congr 1
  change (m.factorial:k)⁻¹ * ((Star.Occurrence.multiplicity j:k) *
      koszulSign k (Cut.reorderEuler o j + Star.Tau.original (aero j).1 c _)) = _
  rw [HigherReconstruction.BarMarked.koszulSign_add,
    show Weight.χ k (Cut.reorderEuler o j) = koszulSign k (Cut.reorderEuler o j) from rfl]
  ac_rfl

end Singleton
open Singleton

variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

def tensorSum {m : ℕ} (j : Fin 1 → Weight.Key I) (w : Fin m → E P) : BarTriangular.Letters k (E P) :=
  P.basic.repr (∑ c : Colour 0 m I, if binds (Star.graph m) c (profile j) then
    Cubic.tensor P o j w (A.volumes 0 m) (Star.graph m) c else 0)

theorem first_tensor_list (j : Fin 1 → Weight.Key I) (w : List (E P)) :
    first o P (j 0) w = tensorSum A o P j w.get := by
  unfold tensorSum
  have hj : j = fun _ => j 0 := funext fun i => congrArg j (Subsingleton.elim i 0)
  generalize j 0 = p at hj ⊢
  subst j
  unfold first
  apply congrArg P.basic.repr
  have f : Star.Occurrence.colourings p w.length =
      Finset.univ.filter (fun c => c ∈ Star.Occurrence.colourings p w.length) := by
    ext c
    simp
  rw [Finset.smul_sum,f,Finset.sum_filter]
  refine Fintype.sum_equiv (collect (m:=w.length) (I:=I)) (M:=Exterior k I) _ _ ?_
  intro c
  change _ = if binds (Star.graph w.length) (colour c) (profile (fun _ => p)) then
    Cubic.tensor P o (fun _ => p) w.get (A.volumes 0 w.length) (Star.graph w.length) (colour c) else 0
  by_cases h : binds (Star.graph w.length) (colour c) (profile (fun _ => p))
  · rw [if_pos h,if_pos ((binds_iff p c).mp h),tensor_at P o A p c w.get h,smul_smul]
  · rw [if_neg h,if_neg (fun g => h ((binds_iff p c).mpr g))]

theorem first_tensor (j : Fin 1 → Weight.Key I) (w : Fin m → E P) :
    first o P (j 0) (List.ofFn w) =
      P.basic.repr (∑ c : Colour 0 m I, if binds (Star.graph m) c (profile j) then
        Cubic.tensor P o j w (A.volumes 0 m) (Star.graph m) c else 0) := by
  have e : (⟨(List.ofFn w).length,(List.ofFn w).get⟩ : Σ n, Fin n → E P) = ⟨m,w⟩ :=
    List.equivSigmaTuple.apply_symm_apply ⟨m,w⟩
  have h := congrArg (fun t : Σ n, Fin n → E P => tensorSum A o P j t.2) e
  exact (first_tensor_list A o P j (List.ofFn w)).trans h

theorem selected_singleton_tensor (j : Fin 1 → Weight.Key I) (w : Fin m → E P) :
    (Cubic.selected A o P).program.table o [j 0] (List.ofFn w) =
      P.basic.repr (∑ c : Colour 0 m I, if binds (Star.graph m) c (profile j) then
        Cubic.tensor P o j w (A.volumes 0 m) (Star.graph m) c else 0) :=
  (first_selected A o P (j 0) (List.ofFn w)).trans (first_tensor A o P j w)

#print axioms selected_singleton_tensor
#print axioms Singleton.tensor_at
#print axioms first_tensor
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end


