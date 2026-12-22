import HigherReconstruction.HRFormsSeedLift
import HigherReconstruction.HRFormsActualOps
import HigherReconstruction.HRFormsBlock
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! ## Observer -/
/-! Apply a linear functional to the projected identity in the full
cochain space. This is an arbitrary linear extension of the *actual*
quotient map. Every use on a positive cochain is independent of the
extension. We never assert compatibility on arbitrary other degrees. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 90000
variable (P : Palette k I) (W : ℕ)

def observe (m : ℕ) (d : ℤ) : Arrays P →ₗ[k] Trunc P .even (W:ℤ) d m :=
  Classical.choose (LinearMap.exists_extend (IntervalQuotient.cut P .even (W:ℤ) d m))

theorem observe_at (m : ℕ) (d : ℤ) (x : Pos P .even (W:ℤ) d) :
    observe P W m d x.val = IntervalQuotient.cut P .even (W:ℤ) d m x :=
  DFunLike.congr_fun (Classical.choose_spec
    (LinearMap.exists_extend (IntervalQuotient.cut P .even (W:ℤ) d m))) x

theorem observe_d [CharZero k] (m : ℕ) (d : ℤ) (x : Arrays P)
    (hx : x ∈ Pos P .even (W:ℤ) d) :
    IntervalQuotient.d P .even (W:ℤ) d m (observe P W m d x) =
      observe P W m (d+1) (dAt P .even d x) := by
  let u : Pos P .even (W:ℤ) d := ⟨x,hx⟩
  change IntervalQuotient.d P .even (W:ℤ) d m (observe P W m d u.val) =
    observe P W m (d+1) (IntervalQuotient.D P .even (W:ℤ) d u).val
  rw [observe_at,observe_at,IntervalQuotient.cut_d]

theorem observe_b (m : ℕ) (d e : ℤ) (x y : Arrays P)
    (hx : x ∈ Pos P .even (W:ℤ) d) (hy : y ∈ Pos P .even (W:ℤ) e) :
    IntervalQuotient.b P .even (W:ℤ) d e m (observe P W m d x) (observe P W m e y) =
      observe P W m (d+e) (br P .even d e x y) := by
  let u : Pos P .even (W:ℤ) d := ⟨x,hx⟩
  let v : Pos P .even (W:ℤ) e := ⟨y,hy⟩
  change IntervalQuotient.b P .even (W:ℤ) d e m (observe P W m d u.val)
    (observe P W m e v.val) = observe P W m (d+e) (br P .even d e u.val v.val)
  rw [← IntervalQuotient.B_val (M:=(W:ℤ)) u v,observe_at,observe_at,observe_at,
    IntervalQuotient.cut_b]

theorem observe_outCut (T : Series P W) (p : Fin r → ℤ) (h : 0<r) (m : ℕ)
    (v : ∀ i, Full k I W p i) :
    outCut T p h m v = observe P W m ((∑ i,p i)+1)
      (eval T (List.ofFn (fun i => (p i,(v i).val)))) :=
  (observe_at P W m _ (positive T p h v)).symm

#print axioms observe_at
#print axioms observe_d
#print axioms observe_b
#print axioms observe_outCut
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## View -/
/-! Sparse evaluation, expressed by a single linear projection from
Arrays ⊗ Ω. The projection is applied after the full Taylor word, with
its actual exterior degree selected. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 90000

def view (P : Palette k I) (W m n : ℕ) (d : ℤ) :
    Arrays P ⊗[k] Forms k n →ₗ[k] Trunc P .even (W:ℤ) d m ⊗[k] Forms k n :=
  (observe P W m d).rTensor (Forms k n)

theorem move_view {p q : ℤ} (h : p=q) (z : Arrays P ⊗[k] Forms k n) :
    moveOutput P W m n h (view P W m n (p+1) z) = view P W m n (q+1) z := by
  subst q; rfl

theorem view_atom (p e : Fin r → ℤ) (z : Arrays P) (a : Fin r → Forms k n) (d : ℤ) :
    view P W m n d (HRForms.atom p e z a) =
      HRForms.atom p e (observe P W m d z) a := by
  rw [view,HRForms.atom,map_smul,LinearMap.rTensor_tmul]
  rfl

def Seed.letter {t : ℤ} (z : Seed k I W n t) : Letter k I := (t-z.a,z.v.val)

def seedVal (T : Series P W) (t : Fin r → ℤ) (z : ∀ i, Seed k I W n (t i)) :
    Arrays P ⊗[k] Forms k n :=
  HRForms.atom (fun i => t i-(z i).a) (fun i => ((z i).a:ℤ))
    (eval T (List.ofFn (fun i => (z i).letter))) (fun i => (z i).ω.val)

theorem cut_seed (T : Series P W) (t : Fin r → ℤ) (h : 0<r) (m f : ℕ)
    (z : ∀ i, Seed k I W n (t i)) :
    cutRow T t h m n f (fun i => (z i).liftAt m) =
      if (∑ i,(z i).a) = f then
        view P W m n (((∑ i,t i)-f)+1) (seedVal T t z)
      else 0 := by
  split
  next he =>
    have q := cut_at_pure T t h m (fun i => (z i).a) he (fun i => (z i).v)
      (fun i => (z i).ω)
    rw [observe_outCut,← view_atom,move_view] at q
    exact q
  next he => exact cut_wrong T t h z m he

#print axioms move_view
#print axioms view_atom
#print axioms cut_seed
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## Words -/
/-! Word notation for an arbitrary finite alphabet of pure zero inputs.
Every formula remembers the full shifted word and its actual forms;
list multiplication below is in Ω and is not commutative in general. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 90000
abbrev ZeroSeed (k I : Type) [Field k] [DecidableEq I] (W n : ℕ) := Seed k I W n 0

namespace Pieces
variable (u v : List (ZeroSeed k I W n))
def extD := (u.map Seed.a).sum
def base := u.map Seed.letter
def fe := u.map fun z => (z.letter.1,(z.a:ℤ))
def prod := (u.map fun z => z.ω.val).prod

omit [Fintype I] in
theorem D_base : D (base u) = -(extD u:ℤ) := by
  induction u with
  | nil => simp [base,D,extD]
  | cons z u ih =>
    simp only [base,D,extD,List.map_cons,List.sum_cons,Nat.cast_add,Seed.letter] at ih ⊢
    omega

omit [Fintype I] in
theorem base_adm : admissible W (base u) := by
  intro z hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  exact a.v.property

omit [Fintype I] in
theorem formSum_fe : formSum (fe u) = (extD u:ℤ) := by
  simp [formSum,fe,extD,Function.comp_def]

omit [Fintype I] in
theorem lieSum_fe : lieSum (fe u) = -(extD u:ℤ) := by
  rw [← D_base]
  simp [lieSum,fe,D,base,Function.comp_def]

omit [Fintype I] in
theorem extD_append : extD (u++v) = extD u + extD v := by simp [extD]

omit [Fintype I] in
theorem extD_fn (z : Fin r → ZeroSeed k I W n) :
    extD (List.ofFn z) = ∑ i, (z i).a := by rw [extD,List.map_ofFn,Fin.sum_ofFn]; rfl

def value (T : Series P W) :=
  Weight.χ k (block (fe u)) • (eval T (base u) ⊗ₜ[k] prod u)

theorem value_fn (T : Series P W) (z : Fin r → ZeroSeed k I W n) :
    value (List.ofFn z) T = seedVal T (fun _ => 0) z := by
  let p := fun i => (z i).letter.1
  let e := fun i => ((z i).a:ℤ)
  have hp : fe (List.ofFn z) = profile p e := by rw [fe,List.map_ofFn]; rfl
  rw [value,hp,block_crossing,base,prod,List.map_ofFn,List.map_ofFn]
  rfl

theorem value_nil (T : Series P W) :
    value ([] : List (ZeroSeed k I W n)) T = 0 := by
  simp [value,base,eval,T.zero]

#print axioms D_base
#print axioms base_adm
#print axioms value_fn
#print axioms value_nil
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## Small -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 90000

namespace Seed
variable (z y : Seed k I W n 0) (o : Weight.Labels I)

def step : Seed k I W n 1 where
  a := z.a + 1
  v := ⟨z.v.val, by
    rw [show (1:ℤ)-((z.a+1:ℕ):ℤ)+1=0-(z.a:ℤ)+1 by omega]
    exact z.v.property⟩
  ω := ⟨Weight.χ k (-(z.a:ℤ)) • HRForms.d k n z.ω.val,by
    apply Submodule.smul_mem
    rw [Nat.cast_succ]
    exact Hom.diff z.ω.property⟩

def join : Seed k I W n 1 where
  a := z.a + y.a
  v := ⟨Weight.χ k (0-(z.a:ℤ)) •
      (Weight.Shell.B o k W (0-z.a+1) (0-y.a+1) z.v y.v).val,by
    rw [show (1:ℤ)-((z.a+y.a:ℕ):ℤ)+1=(0-z.a+1)+(0-y.a+1) by omega]
    exact Submodule.smul_mem _ _ (Weight.Shell.B o k W (0-z.a+1) (0-y.a+1) z.v y.v).property⟩
  ω := ⟨Weight.χ k ((z.a:ℤ)*(-(y.a:ℤ))) • (z.ω.val * y.ω.val), by
    apply Submodule.smul_mem
    rw [Nat.cast_add]
    exact Hom.times z.ω.property y.ω.property⟩

omit [Fintype I] in
theorem step_v : z.step.v.val = z.v.val := rfl

omit [Fintype I] in
theorem step_w : z.step.ω.val = Weight.χ k (-(z.a:ℤ)) • HRForms.d k n z.ω.val := rfl

theorem join_w : (z.join y o).ω.val =
    Weight.χ k ((z.a:ℤ)*(-(y.a:ℤ))) • (z.ω.val * y.ω.val) := rfl

end Seed
#print axioms Seed.step_w
#print axioms Seed.join_w
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
