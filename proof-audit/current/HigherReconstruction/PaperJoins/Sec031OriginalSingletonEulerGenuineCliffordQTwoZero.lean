import HigherReconstruction.PaperJoins.Sec031OriginalEulerAllGroundPowersAndCliffordLeibniz
import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalCliffordProductAndMovedDifferential

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap

private theorem arity_actual_odd_euler31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (r : ℤ) (w : List (P.S × ℤ)) (hw : w.length ≠ 1) :
    physicalOddCF31 A o P [⟨{none},r,0⟩] w = 0 := by
  classical
  let j : Weight.Key I := ⟨{none},r,0⟩
  have off (v : List (P.S × ℤ)) (hv : v.length ≠ 1) :
      Unsuspend.component A o P [j] v = 0 := by
    have h := congrFun (original_signed_singleton_is_cut31 A o P j) v
    have cut := HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.singleton_other
      P o (Star.eulerCell I) (r+1,∅) hv v.get
    rw [Star.euler_key,List.ofFn_get] at cut
    change Weight.χ k (Unsuspend.twist (Unsuspend.susp P) v) •
      Unsuspend.component A o P [j] v = _ at h
    rw [show HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut.singleton P o j v = 0
      from cut] at h
    have hh := congrArg (fun z : (P.S × ℤ →₀ k) =>
      Weight.χ k (Unsuspend.twist (Unsuspend.susp P) v) • z) h
    simpa only [← mul_smul,Weight.sign_square,one_smul,smul_zero] using hh
  change physicalOddCF31 A o P [j] w = _
  unfold physicalOddCF31
  dsimp only
  split <;> simp [off,hw]

private theorem physical_odd_product_arity31 (P : Palette k I)
    (w : List (P.S × ℤ)) (hw : w.length ≠ 2) : actualOrdinaryOddProduct31 P w = 0 := by
  match w with
  | [] | [_] | _::_::_::_ => rfl
  | [_,_] => exact (hw rfl).elim

section BraceArity
variable {F S : Type} [Field F]

private theorem no_wrong_arity_ordinary_brace31 (g : S → ℤ) (q : ℤ)
    (f h : HigherReconstruction.OddRoof.Taylor.Co F S) (m n : ℕ)
    (hf : ∀ u : List S, u.length ≠ m → f u = 0)
    (hh : ∀ u : List S, u.length ≠ n → h u = 0)
    (w : List S) (hw : w.length + 1 ≠ m+n) :
    Unsuspend.ordinaryBrace g q f h w = 0 := by
  classical
  let term (c : List S × List S × List S) :=
      koszulSign F (Unsuspend.bullet g q c.1 c.2.1 c.2.2) •
        Finsupp.linearCombination F (fun a => f (c.1 ++ a::c.2.2)) (h c.2.1)
  change ((allCuts w).map term).sum = 0
  have same : (allCuts w).map term = (allCuts w).map (fun _ => (0 : S →₀ F)) := by
    apply List.map_congr_left
    rintro ⟨l,y,r⟩ hc
    have he := congrArg List.length (cuts_eq hc)
    simp only [List.length_append] at he
    by_cases hi : y.length = n
    · have houter (z : S) : f (l++z::r) = 0 := by
        apply hf
        simp only [List.length_append,List.length_cons]
        omega
      have e : (fun z => f (l++z::r)) = (fun _ => (0 : S →₀ F)) := funext houter
      dsimp only [term]
      rw [e]
      simp [Finsupp.linearCombination_apply,Finsupp.sum]
    · dsimp only [term]
      rw [hh _ hi,map_zero,smul_zero]
  rw [same]
  have zeros (l : List (List S × List S × List S)) :
      (l.map (fun _ => (0 : S →₀ F))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons _ _ _ => simp
  exact zeros _
end BraceArity

/-- Equality of the two genuine original ordinary braces on the entire
ground complex, not merely after restriction or in cohomology. -/
theorem original_odd_euler_real_braces31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (r : ℤ) :
    Unsuspend.ordinaryBrace (wt true P.g) (2*r) (actualOrdinaryOddProduct31 P)
       (physicalOddCF31 A o P [⟨{none},r,0⟩]) =
    Unsuspend.ordinaryBrace (wt true P.g) 1 (physicalOddCF31 A o P [⟨{none},r,0⟩])
       (actualOrdinaryOddProduct31 P) := by
  classical
  let U := physicalOddCF31 A o P [⟨{none},r,0⟩]
  let M := actualOrdinaryOddProduct31 P
  let g := wt true P.g
  change Unsuspend.ordinaryBrace g (2*r) M U = Unsuspend.ordinaryBrace g 1 U M
  funext w
  by_cases hw : w.length = 2
  · rcases w with _ | ⟨⟨x,i⟩,t⟩
    · simp at hw
    rcases t with _ | ⟨⟨y,j⟩,tail⟩
    · simp at hw
    rcases tail with _ | ⟨a,t⟩
    · have hl : koszulSign k (Unsuspend.bullet g (2*r) [] [(x,i)] [(y,j)]) = 1 := by
        rw [show Unsuspend.bullet g (2*r) [] [(x,i)] [(y,j)] = 2*r*1 by
          simp [Unsuspend.bullet,Unsuspend.internal,degree],
          HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.sign_pair (k:=k)]
      have hr : koszulSign k (Unsuspend.bullet g (2*r) [(x,i)] [(y,j)] []) = 1 := by
        rw [show Unsuspend.bullet g (2*r) [(x,i)] [(y,j)] [] =
              2*r*(g (x,i)+2) by
              simp [Unsuspend.bullet,Unsuspend.internal,degree]; ring,
            HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.sign_pair (k:=k)]
      have hc : koszulSign k (Unsuspend.bullet g 1 [] [(x,i),(y,j)] []) = 1 := by
        rw [show Unsuspend.bullet g 1 [] [(x,i),(y,j)] [] = 0 by
          simp [Unsuspend.bullet,Unsuspend.internal,degree]]
        rfl
      have u0 : U [] = 0 := arity_actual_odd_euler31 A o P r [] (by simp)
      have u2 : U [(x,i),(y,j)] = 0 := arity_actual_odd_euler31 A o P r _ (by simp)
      have u1 (z : P.S) (t : ℤ) : U [(z,t)] = Finsupp.single (z,t+2*r) ((t:k)/2) :=
        original_odd_euler_unary_all31 A o P r t z
      have lei := original_odd_euler_graph_leibniz31 A o P r x y i j
      change Finsupp.linearCombination k (fun z => U [z]) _ = _ at lei
      rw [original_odd_euler_unary_all31,original_odd_euler_unary_all31,unrepr,unrepr,
        smul_mul_assoc,mul_smul_comm,map_smul,map_smul] at lei
      calc
        _ = ((i:k)/2) • P.odd.repr (P.odd (x,i+2*r)*P.odd (y,j)) +
            ((j:k)/2) • P.odd.repr (P.odd (x,i)*P.odd (y,j+2*r)) := by
              simp [Unsuspend.ordinaryBrace,allCuts,splits,M,actualOrdinaryOddProduct31,
                u0,u2,u1,hl,hr]
        _ = Finsupp.linearCombination k (fun z => U [z])
              (P.odd.repr (P.odd (x,i)*P.odd (y,j))) := lei.symm
        _ = _ := by
          simp [Unsuspend.ordinaryBrace,allCuts,splits,M,actualOrdinaryOddProduct31,hc]
    · simp at hw
  · have hm : ∀ u : List (P.S × ℤ), u.length ≠ 2 → M u = 0 := physical_odd_product_arity31 P
    have hu : ∀ u : List (P.S × ℤ), u.length ≠ 1 → U u = 0 := arity_actual_odd_euler31 A o P r
    rw [no_wrong_arity_ordinary_brace31 g (2*r) M U 2 1 hm hu w (by omega),
        no_wrong_arity_ordinary_brace31 g 1 U M 1 2 hu hm w (by omega)]

/-- A full kernel target for one original infinite singleton family:
every integral Euler weight, all words, actual Clifford algebra. -/
theorem original_odd_euler_genuine_QTwo_zero31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (r : ℤ) :
    Unsuspend.Q₂ (wt true P.g) 1 (Weight.deg ({(none : Option I)} : Finset (Option I)) r)
      (actualOrdinaryOddProduct31 P) (physicalOddCF31 A o P [⟨{none},r,0⟩]) = 0 := by
  have value : Weight.deg ({(none : Option I)} : Finset (Option I)) r = 2*r := by simp [Weight.deg]
  have e : koszulSign k (1*(2*r)) = 1 := by
    simpa only [one_mul,mul_one] using
      (HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.sign_pair (k:=k) r 1)
  rw [value,Unsuspend.Q₂,Unsuspend.gersten,e,one_smul,
      original_odd_euler_real_braces31 A o P r,sub_self,smul_zero]

#print axioms original_odd_euler_genuine_QTwo_zero31

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
