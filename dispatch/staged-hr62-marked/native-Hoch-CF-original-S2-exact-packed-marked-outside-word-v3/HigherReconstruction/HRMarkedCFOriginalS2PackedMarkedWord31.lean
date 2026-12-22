import HigherReconstruction.HRMarkedCFOriginalS2OuterIncomingExactPath31
import HigherReconstruction.HRMarkedCFOriginalS2OutsideMarkedSlots31

/-! The original actual outside slot order, retaining only arrows
which hit the genuine cluster, gives precisely the existing ordered
Leibniz path. Both true target Fin position and actual original
colour are read for every literal marked arrow. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1800000

theorem cfActualFilterMap_keep31 {A B : Type*} (l : List A) (p : A → Bool) (f : A → Option B)
    (hF : ∀ a, p a = false → f a=none) :
    l.filterMap f = (l.filter p).filterMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : p a with
    | false => simp [ha,hF a ha,ih]
    | true => simp [ha,List.filterMap_cons,ih]

theorem cfActualOfFnFilterMap_some31 {A B : Type*} {n : ℕ}
    (f : Fin n → A) (z : A → Option B) (g : Fin n → B)
    (hG : ∀ j, z (f j)=some (g j)) :
    (List.ofFn f).filterMap z = List.ofFn g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [List.filterMap_cons,hG (0:Fin (n+1))]
    rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hG i.succ)]

def cfOriginalS2OuterMarkTargetIndex31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) : Option (Fin (F.aerials.card+F.grounds.card)) :=
  let t := (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2
  if ht : inside F.aerials F.grounds t then some ((cfOriginalS2ClusterFin31 F L).symm ⟨t,ht⟩) else none

def cfOriginalS2OuterPackedWord31 (u : CFOriginalS2RefillSelection31 F L h)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I) (l : List (CFOriginalS2OutsideAxis31 F L h)) :
    List (Fin (F.aerials.card+F.grounds.card) × Option I) :=
  l.filterMap (fun i => (cfOriginalS2OuterMarkTargetIndex31 F L h u i).map (fun j => (j,co i)))

theorem cfOriginalS2OuterPackedWord_full31 (u : CFOriginalS2RefillSelection31 F L h)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I) :
    let rs := cfOriginalS2OutsideMarkColours31 F L h co
    let p := (cfOriginalS2OutsideColourChoicesEquiv31 F L h co).symm u
    cfOriginalS2OuterPackedWord31 F L h u co (cfActualFactorSlots31 (cfActualOutsideFactor31 F L h).factor) =
      List.ofFn (fun j => (p j,rs.get j)) := by
  dsimp only
  let T := (cfActualOutsideFactor31 F L h).factor
  let mark : CFOriginalS2OuterVertex31 F := .inr (cfOriginalS2MarkedGround31 F L)
  let p : T.Axis → Bool := fun j => decide ((T.edge j).2=mark)
  let f := fun i : T.Axis => (cfOriginalS2OuterMarkTargetIndex31 F L h u i).map (fun j => (j,co i))
  change (cfActualFactorSlots31 T).filterMap f = _
  have hp (i : T.Axis) (hf : p i=false) : f i=none := by
    have ht : ¬ (T.edge i).2=mark := by
      intro v
      have htrue : p i=true := decide_eq_true v
      exact Bool.noConfusion (hf.symm.trans htrue)
    have hn : ¬ inside F.aerials F.grounds (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 :=
      fun v => ht ((cfOriginalS2OuterRefillTarget_marked31 F L h u i).mp v)
    simp [f,cfOriginalS2OuterMarkTargetIndex31,hn]
  rw [cfActualFilterMap_keep31 _ p f hp]
  have hh : (cfActualFactorSlots31 T).filter p = cfOriginalS2OutsideMarkedSlots31 F L h :=
    cfActualFactorSlots_filter31 T mark
  rw [hh,cfOriginalS2OutsideMarkSlots_ofFn31 F L h co]
  apply cfActualOfFnFilterMap_some31
  intro j
  let E := cfOriginalS2OutsideColourSlotsEquiv31 F L h co
  let z := (cfOriginalS2OutsideColourChoicesEquiv31 F L h co).symm u
  let v := (cfOriginalS2RefillOutsideArc31 F L h (E j).val (u (E j).val)).2
  have Ht : v = ((cfOriginalS2ClusterFin31 F L) (z j)).val :=
    cfOriginalS2ReattachedChoice_target31 F L h co u j
  have H : inside F.aerials F.grounds v :=
    Ht.symm ▸ ((cfOriginalS2ClusterFin31 F L) (z j)).property
  have hE : (⟨v,H⟩ : {w : Vertex b m // inside F.aerials F.grounds w}) =
    (cfOriginalS2ClusterFin31 F L) (z j) := Subtype.ext Ht
  have hc := cfOriginalS2OutsideMarkColours_get31 F L h co j
  have hindex : cfOriginalS2OuterMarkTargetIndex31 F L h u (E j).val = some (z j) := by
    change (if H' : inside F.aerials F.grounds v then
      some ((cfOriginalS2ClusterFin31 F L).symm ⟨v,H'⟩) else none) = some (z j)
    rw [dif_pos H,hE,Equiv.symm_apply_apply]
  change (cfOriginalS2OuterMarkTargetIndex31 F L h u (E j).val).map (fun i => (i,co (E j).val)) =
    some (z j,(cfOriginalS2OutsideMarkColours31 F L h co).get j)
  rw [hindex,Option.map_some,hc]

#print axioms cfActualFilterMap_keep31
#print axioms cfActualOfFnFilterMap_some31
#print axioms cfOriginalS2OuterPackedWord_full31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
