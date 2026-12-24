import HigherReconstruction.PaperJoins.Sec031OriginalOddEmptySourceIsFullCliffordProduct
import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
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
open HigherReconstruction.HHBarMap

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
/-- The ordinary true Clifford product in an inserted pair has a FIXED
finite summation support obtained from the actual unshifted exterior product.
Neither input period nor any other exterior test letter is restricted. -/
theorem native_true_clifford_pair_linear_combination31
    (P : Palette k I) (x y : P.S) (b c : ℤ) {V : Type} [AddCommGroup V] [Module k V]
    (f : E P → V) :
    Finsupp.linearCombination k f (actualOrdinaryOddProduct31 P [(x,b),(y,c)]) =
      koszulSign k (b*(P.g y+1)) •
        (P.basic.repr (x.val*y.val)).sum (fun z s => s • f (z.1,b+c)) := by
  classical
  let B := P.basic.repr (x.val*y.val)
  have signed : actualOrdinaryOddProduct31 P [(x,b),(y,c)] =
      koszulSign k (b*(P.g y+1)) • shift (b+c) (double B) := by
    change P.odd.repr (P.odd (x,b)*P.odd (y,c)) = _
    rw [P.odd_eq,P.odd_eq,side_mul _ _ _ _ _ (P.repr_sign y),map_smul,P.odd_translate]
  rw [signed,map_smul]
  apply congrArg (fun z : V => koszulSign k (b*(P.g y+1)) • z)
  let T := ((Finsupp.linearCombination k f).comp (shift (b+c))).comp double
  change T B = B.sum _
  conv_lhs => rw [← Finsupp.sum_single B,map_finsuppSum]
  apply Finsupp.sum_congr
  rintro ⟨z,h⟩ hz
  have zero : h = 0 := P.product_zero x y (z,h) hz
  subst h
  simp [T,LinearMap.comp_apply]

/-- This is the *actual* interior cut with the outer graph unchanged.
In particular β_i and β_(i+1) enter its outer sample only by addition;
the stable original structure coefficients cannot hide higher powers. -/
theorem native_true_clifford_interior_graph_summand31 {K : Type*} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (l r : List (E P)) (x y : P.S) (b c : ℤ) :
    Finsupp.linearCombination k (fun a => physicalOddCF31 A o P [j] (l++a::r))
        (actualOrdinaryOddProduct31 P [(x,b),(y,c)]) =
      koszulSign k (b*(P.g y+1)) • (P.basic.repr (x.val*y.val)).sum
        (fun z t => t • physicalOddCF31 A o P [j] (l++(z.1,b+c)::r)) :=
  native_true_clifford_pair_linear_combination31 P x y b c _


/-- Exact Koszul cancellation for a genuine product insertion in a
nonzero original PBW structure coefficient. No affine continuation has
been assumed. Normalizing the outer word leaves the SAME bare sign at
all periods, including odd and negative b,c. -/
theorem native_original_product_cut_scalar_constant31
    (P : Palette k I) (l r : List (E P)) (x y : P.S) (b c : ℤ)
    (z : E P) (hz : z∈(P.basic.repr (x.val*y.val)).support) :
    let d := fun s : P.S => P.g s+1
    let xy : List (E P) := [(x,b),(y,c)]
    let newWord := l++(z.1,b+c)::r
    koszulSign k (Unsuspend.bullet (wt true P.g) 1 l xy r) *
      koszulSign k (b*(P.g y+1)) =
      (koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d (l++xy++r)) *
       koszulSign k (Unsuspend.bullet P.g 1 (l.map Prod.fst) (xy.map Prod.fst) (r.map Prod.fst))) *
       koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d newWord) := by
  dsimp only
  let d := fun s : P.S => P.g s+1
  let xy : List (E P) := [(x,b),(y,c)]
  have orig : origin d xy = P.g x+1+(P.g y+1) := by simp [origin,degree,d,xy]
  have geom : P.g z.1+1 = origin d xy+0 := by
    rw [orig,add_zero]
    have e := P.product_order x y z hz
    simp [Palette.g,e]
  have width : (1:ℤ) - (xy.length:ℤ)+1 = 0+2*0 := by simp [xy]
  have cut := originalOdd_QTwo_cut31 P.g l xy r z.1 0 0 1 geom width
  have cx : HigherReconstruction.Characteristic.Unfold.cross true d xy = b*(P.g y+1) := by
    simp [HigherReconstruction.Characteristic.Unfold.cross,origin,step,degree,xy,d]
  have ch : charge true xy = b+c := by simp [charge,step,xy]
  dsimp only at cut
  change HigherReconstruction.Characteristic.Unfold.cross true d xy +
    HigherReconstruction.Characteristic.Unfold.cross true d ((l++[(z.1,charge true xy+2*0)])++r) +
    Unsuspend.bullet (wt true P.g) 1 l xy r =
    HigherReconstruction.Characteristic.Unfold.cross true d ((l++xy)++r) +
    Unsuspend.bullet P.g 1 (l.map Prod.fst) (xy.map Prod.fst) (r.map Prod.fst) +
    2*((0+0)*charge true l+0*origin d r) at cut
  simp only [cx,ch,mul_zero,zero_mul,add_zero,List.append_assoc,List.singleton_append] at cut
  let A := koszulSign k (b*(P.g y+1))
  let C := koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d (l++(z.1,b+c)::r))
  let F := koszulSign k (Unsuspend.bullet (wt true P.g) 1 l xy r)
  let G := koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d (l++(xy++r)))
  let H := koszulSign k (Unsuspend.bullet P.g 1 (l.map Prod.fst) (xy.map Prod.fst) (r.map Prod.fst))
  have v : A*C*F = G*H := by
    change koszulSign k _ * koszulSign k _ * koszulSign k _ = koszulSign k _ * koszulSign k _
    rw [← HigherReconstruction.BarMarked.koszulSign_add,← HigherReconstruction.BarMarked.koszulSign_add,
        ← HigherReconstruction.BarMarked.koszulSign_add,cut]
  have c2 : C*C=1 := Weight.sign_square _
  rw [List.append_assoc]
  change F*A=(G*H)*C
  calc
    _ = (F*A)*(C*C) := by rw [c2,mul_one]
    _ = (A*C*F)*C := by ring
    _ = _ := congrArg (·*C) v

#print axioms native_original_product_cut_scalar_constant31

#print axioms native_true_clifford_interior_graph_summand31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
