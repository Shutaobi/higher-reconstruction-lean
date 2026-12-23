import HigherReconstruction.OddRoofCFMatch
import HigherReconstruction.OddRoofCFSlotU

/- A correct-order, nonzero coefficient in the source of the selected (7).
No graph weight, A.5, sign assignment, quasi-isomorphism or integral is an input. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.NativeBilateralCell31
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped Classical BigOperators
set_option maxHeartbeats 1300000

abbrev nonlinearEuler31 : Weight.Key Unit := ⟨{none},1,0⟩
abbrev oddSquare31 (r : ℤ) : Weight.Key Unit := ⟨{some ()},r,Finsupp.single () 2⟩

variable {k : Type} [Field k]
private abbrev monX : MvPowerSeries Unit k :=
  MvPowerSeries.monomial (Finsupp.single () 2) 1

/-- Identify the native input by ALL its original coefficient reads; never
choose a monomial representative of a cohomology class. -/
private theorem atom_blade (j : Weight.Key Unit) :
    Cut.keyAtom j (1:k) =
      Weight.blade j.s (mon j.r (MvPowerSeries.monomial j.e (1:k))) := by
  classical
  rcases j with ⟨S,R,E⟩
  funext T
  apply Finsupp.ext
  intro q
  apply MvPowerSeries.ext
  intro d
  change Weight.entry (⟨T,q,d⟩ : Weight.Key Unit) (Cut.keyAtom ⟨S,R,E⟩ (1:k)) =
    MvPowerSeries.coeff d ((Weight.blade S (mon R (MvPowerSeries.monomial E (1:k))) T) q)
  rw [Cut.entry_keyAtom]
  have key_eq : (⟨T,q,d⟩ : Weight.Key Unit) = ⟨S,R,E⟩ ↔ T=S ∧ q=R ∧ d=E := by
    constructor
    · intro h
      exact ⟨congrArg Weight.Key.s h, congrArg Weight.Key.r h, congrArg Weight.Key.e h⟩
    · rintro ⟨rfl,rfl,rfl⟩
      rfl
  simp only [key_eq]
  by_cases hs : T=S
  · subst T
    by_cases hq : q=R <;> by_cases hd : d=E <;>
      simp_all [Weight.blade,mon,MvPowerSeries.coeff_monomial]
  · have st : S≠T := Ne.symm hs
    simp [hs,st,Weight.blade]

private theorem half2 (o : Weight.Labels Unit) (p q : LP k Unit) :
    Weight.half o p q =
      Weight.wedgeL o (Weight.dL none p) (Weight.contractL o none q) +
      Weight.wedgeL o (Weight.dL (some ()) p) (Weight.contractL o (some ()) q) := by
  funext S
  change (∑ i : Option Unit, (Weight.wedgeL o (Weight.dL i p) (Weight.contractL o i q)) S) = _
  simp only [Fintype.sum_option,Fintype.sum_unique]
  rfl

private theorem dBlade (c : Option Unit) (S : Finset (Option Unit)) (a : La k Unit) :
    Weight.dL c (Weight.blade S a) = Weight.blade S (applyCoordinate c a) := by
  funext T
  rw [Weight.d_apply]
  by_cases h : S=T <;> simp [Weight.blade,h]

private theorem coordY :
    Weight.dL (some ()) (Weight.blade {none} (mon 1 (1:MvPowerSeries Unit k))) = 0 := by
  rw [dBlade,applyCoordinate,dx_mon]
  funext T
  by_cases h : ({none}:Finset (Option Unit))=T <;> simp [Weight.blade,h,mon]

private theorem coordX :
    Weight.dL none (Weight.blade {some ()} (mon 1 (monX (k:=k)))) =
      Weight.blade {some ()} (-mon 1 (monX (k:=k))) := by
  rw [dBlade]
  apply congrArg (Weight.blade {some ()})
  change -uEuler (mon 1 (monX (k:=k))) = _
  rw [uEuler_mon,Int.cast_one,one_mul]

private theorem contractY (o : Weight.Labels Unit) :
    Weight.contractL o none (Weight.blade {none} (mon 1 (1:MvPowerSeries Unit k))) =
      Weight.blade ∅ (mon 1 (1:MvPowerSeries Unit k)) := by
  rw [show ({none}:Finset (Option Unit)) = insert none ∅ from rfl,Weight.inserted]
  all_goals simp [Weight.belowCount]

private theorem wedgeXY (o : Weight.Labels Unit) :
    Weight.wedgeL o (Weight.blade {some ()} (-mon 1 (monX (k:=k))))
        (Weight.blade ∅ (mon 1 (1:MvPowerSeries Unit k))) =
      -(Weight.blade {some ()} (mon 2 (monX (k:=k)))) := by
  have x0 : HigherReconstruction.ContactFormal.Series.cross (Weight.order o)
      ({some ()}:Finset (Option Unit)) ∅ = 0 := by
    simp [HigherReconstruction.ContactFormal.Series.cross]
  have mm : (mon 1 (monX (k:=k)) : La k Unit) * mon 1 (1:MvPowerSeries Unit k) =
      mon 2 (monX (k:=k)) := calc
    _ = mon ((1:ℤ)+1) (monX (k:=k)*1) := AddMonoidAlgebra.single_mul_single _ _ _ _
    _ = _ := by rw [mul_one,show (1:ℤ)+1=2 by decide]
  rw [Weight.blade_pair,if_pos (by simp),Finset.union_empty,x0,pow_zero,one_mul]
  have hn : (-(mon 1 (monX (k:=k)) : La k Unit)) * mon 1 (1:MvPowerSeries Unit k) =
      -(mon 2 (monX (k:=k))) :=
    (neg_mul (mon 1 (monX (k:=k)) : La k Unit) (mon 1 (1:MvPowerSeries Unit k))).trans
      (congrArg (fun a : La k Unit => -a) mm)
  calc
    _ = Weight.blade {some ()} (-(mon 2 (monX (k:=k)))) :=
      congrArg (Weight.blade ({some ()} : Finset (Option Unit))) hn
    _ = _ := by
      funext S
      by_cases h : ({some ()}:Finset (Option Unit))=S <;> simp [Weight.blade,h]

private theorem raw_halves (o : Weight.Labels Unit) :
    Weight.half o (Cut.keyAtom nonlinearEuler31 (1:k)) (Cut.keyAtom (oddSquare31 1) 1) = 0 ∧
    Weight.half o (Cut.keyAtom (oddSquare31 1) (1:k)) (Cut.keyAtom nonlinearEuler31 1) =
      -(Cut.keyAtom (oddSquare31 2) 1) := by
  have xnone : Weight.contractL o none
      (Weight.blade {some ()} (mon 1 (monX (k:=k)))) = 0 := by
    apply Weight.absent
    simp
  have ysome : Weight.contractL o (some ())
      (Weight.blade {none} (mon 1 (1:MvPowerSeries Unit k))) = 0 := by
    apply Weight.absent
    simp
  rw [atom_blade (k:=k) nonlinearEuler31,atom_blade (k:=k) (oddSquare31 1),
    atom_blade (k:=k) (oddSquare31 2)]
  constructor
  · rw [half2]
    change Weight.wedgeL o _ (Weight.contractL o none
        (Weight.blade {some ()} (mon 1 (monX (k:=k))))) +
      Weight.wedgeL o (Weight.dL (some ())
        (Weight.blade {none} (mon 1 (1:MvPowerSeries Unit k)))) _ = 0
    simp [xnone,coordY]
  · rw [half2]
    change Weight.wedgeL o (Weight.dL none (Weight.blade {some ()} (mon 1 (monX (k:=k)))))
      (Weight.contractL o none (Weight.blade {none} (mon 1 (1:MvPowerSeries Unit k)))) +
      Weight.wedgeL o _ (Weight.contractL o (some ())
        (Weight.blade {none} (mon 1 (1:MvPowerSeries Unit k)))) = _
    rw [ysome,map_zero,add_zero,coordX,contractY,wedgeXY]

/-- Nonzero signed output in the true CF source array, not a count of possible arcs.
This does not assert the ground HKR value or the target half-brace equality. -/
theorem original_B_nonlinear_euler_square31 {k : Type} [Field k] [CharZero k]
    (o : Weight.Labels Unit) :
    CFSource.B o k nonlinearEuler31 (oddSquare31 1) (oddSquare31 2) = 1 := by
  rw [CFSource.match_entry]
  change -Weight.entry (oddSquare31 2)
    (Weight.χ k (deg nonlinearEuler31-1) • Weight.br o (deg nonlinearEuler31)
      (deg (oddSquare31 1)) (Cut.keyAtom nonlinearEuler31 (1:k))
      (Cut.keyAtom (oddSquare31 1) 1)) = 1
  have dy : deg nonlinearEuler31 = 2 := by norm_num [deg,Weight.deg,nonlinearEuler31]
  have dx : deg (oddSquare31 1) = 2 := by norm_num [deg,Weight.deg,oddSquare31]
  obtain ⟨lef,rig⟩ := raw_halves (k:=k) o
  rw [dy,dx,Weight.br_apply,lef,rig]
  change -Weight.entry (oddSquare31 2)
    ((if (2-1:ℤ)%2=0 then (1:k) else -1) •
       (0 - (if (2:ℤ)*2%2=0 then (1:k) else -1) •
          (-(Cut.keyAtom (oddSquare31 2) (1:k))))) = 1
  rw [if_neg (by decide),if_pos (by decide),one_smul,sub_neg_eq_add,zero_add]
  let F : LP k Unit →ₗ[k] k := Weight.entry (oddSquare31 2)
  let t : LP k Unit := Cut.keyAtom (oddSquare31 2) (1:k)
  have ht : F t = (1:k) := by
    change Weight.entry (oddSquare31 2) (Cut.keyAtom (oddSquare31 2) (1:k)) = 1
    rw [Cut.entry_keyAtom,if_pos rfl]
  change -(F ((-1:k) • t)) = (1:k)
  calc
    _ = -((-1:k) • F t) := congrArg (fun z : k => -z) (F.map_smul (-1:k) t)
    _ = _ := by rw [ht,smul_eq_mul,mul_one,neg_neg]

#print axioms original_B_nonlinear_euler_square31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.NativeBilateralCell31
end
