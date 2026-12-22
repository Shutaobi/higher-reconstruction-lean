import HigherReconstruction.DiagonalAngularCFScalarExterior
import HigherReconstruction.DiagonalAngularCFScalarWeights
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
namespace HigherReconstruction.ContactFormal.HKR.CF.Coefficients
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open Laurent
open scoped Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {k h I : Type} [Field k] [Field h] [Fintype I] [DecidableEq I] [CharZero k] [CharZero h]
variable (P : Palette k I) (Q : Palette h I) (f : k →+* h)

theorem euler_word (w : List I) : euler P (wedge k w) = 0 := by
  have hn : Submodule.span k P.S ≤ LinearMap.ker (euler P) := by
    apply Submodule.span_le.mpr
    intro z hz
    change euler P z = 0
    have hh := euler_basis P (⟨z,hz⟩,0)
    have r : P.basic (⟨z,hz⟩,0) = z := by
      rw [P.basic_eq]
      change period k 0 • z = z
      rw [show period k 0 = 1 from rfl,one_smul]
    rw [r] at hh
    simpa using hh
  exact hn (P.span ⟨w,rfl⟩)

theorem euler_map (z : Exterior k I) :
    map (I:=I) f (euler P z) = euler Q (map (I:=I) f z) := by
  have e := P.basic.linearCombination_repr z
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at e
  rw [← e]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul,scalar_smul,scalar_smul,map_smul,P.basic_eq,show P.even b = period k b.2 • b.1.val from rfl,← P.word_eq b.1,
    euler_period,period_smul,wedge_eq,euler_period,euler_word P,euler_word Q,
    smul_zero,smul_zero,zero_add,zero_add,scalar_smul,map_intCast,period_smul,wedge_eq]

theorem du_map (z : Exterior k I) :
    map (I:=I) f (du P z) = du Q (map (I:=I) f z) := by rw [du_apply,du_apply,period_smul,euler_map P Q f]

def hit : Hit k I → Hit h I
  | .theta i => .theta i
  | .partialU r => .partialU r
  | .logU => .logU
  | .weight c => .weight (f c)

theorem hit_map (a : Hit k I) (z : Exterior k I) :
    map (I:=I) f (a.act P z) = (hit f a).act Q (map (I:=I) f z) := by
  cases a with
  | theta i => exact derivative f P i z
  | logU => exact euler_map P Q f z
  | weight c => exact scalar_smul f c z
  | partialU r =>
    change map (I:=I) f ((du P ^ r) z) = (du Q ^ r) (map (I:=I) f z)
    induction r generalizing z with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ,pow_succ]
      change map (I:=I) f ((du P ^ r) (du P z)) = (du Q ^ r) (du Q (map (I:=I) f z))
      rw [ih,du_map P Q f]

theorem incoming_map (a : List (Hit k I)) (z : Exterior k I) :
    map (I:=I) f (incoming P z a) = incoming Q (map (I:=I) f z) (a.map (hit f)) := by
  induction a generalizing z with
  | nil => rfl
  | cons x l ih =>
    simpa only [incoming,List.map_cons,List.foldl_cons,hit_map P Q f] using ih (x.act P z)

theorem wedge_map {J : Type} (r : J → List (Hit k I)) (order : List J)
    (x : Inputs J k I) :
    map (I:=I) f (Laurent.wedge P r order x) =
      Laurent.wedge Q (fun j => (r j).map (hit f)) order (map (I:=I) f ∘ x) := by
  unfold Laurent.wedge
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact incoming_map P Q f _ _

#print axioms euler_map
#print axioms hit_map
#print axioms wedge_map
end HigherReconstruction.ContactFormal.HKR.CF.Coefficients
end


