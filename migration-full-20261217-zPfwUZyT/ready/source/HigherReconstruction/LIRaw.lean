import HigherReconstruction.LIBase

/-! Signed +d convention on the whole shifted dg category. Products
are categorical composition, in row/column order. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open HHPrimitive HHPrimitive.COS HHPrimitive.Anchor HHPrimitive.Anchor.Local
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical
universe u v
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T)

def diff : Letter S → Letters k (Letter S)
  | ⟨(i,j),n,a⟩ => encode S i j (n+1) ((Ch S i j).d n (B S i j n a))

def mult : Letter S → Letter S → Letters k (Letter S)
  | ⟨(i,j),p,a⟩, ⟨(l,r),q,b⟩ =>
    if h : l = j then
      koszulSign k (p-1) • encode S i r (p+q)
        (D.dg.m (show p+q=p+q from rfl) (B S i j p a) (B S j r q (h ▸ b)))
    else 0

def raw : Ops k (Letter S)
  | [a] => diff S a
  | [a,b] => mult S a b
  | _ => 0

variable (i : Slot.{u})
abbrev Cut := Corner.End (inc S) i
def diag (n : ℤ) (a : IX S i i n) : Cut S i := ⟨pos S i i n a,rfl,rfl⟩
def asUnit : Cut S i := ⟨one S i,rfl,rfl⟩

theorem all_diag (x : Cut S i) : ∃ n a, x = diag S i n a := by
  obtain ⟨⟨⟨x,y⟩,n,t⟩,f,g⟩ := x
  change x = i at f
  change y = i at g
  subst x
  subst y
  exact ⟨n,t,rfl⟩

theorem raw_single (n : ℤ) (a : IX S i i n) :
    raw S [(diag S i n a).val] =
      encode S i i (n+1) ((Ch S i i).d n (B S i i n a)) := rfl

theorem raw_pair (n m : ℤ) (a : IX S i i n) (b : IX S i i m) :
    raw S [(diag S i n a).val,(diag S i m b).val] =
      koszulSign k (n-1) • encode S i i (n+m)
        (D.dg.m (show n+m=n+m from rfl) (B S i i n a) (B S i i m b)) := by
  change mult S ⟨(i,i),n,a⟩ ⟨(i,i),m,b⟩ = _
  rw [mult,dif_pos rfl]

theorem raw_closed : Corner.Closed (inc S) (inc S) i (raw S) := by
  intro w b hb
  match w with
  | [] | _::_::_::_ => simp [raw] at hb
  | [a] =>
    obtain ⟨n,x,rfl⟩ := all_diag S i a
    rw [List.map_cons,List.map_nil,raw_single] at hb
    exact (encode_typed S i i _ _ b hb).1
  | [a,c] =>
    obtain ⟨n,x,rfl⟩ := all_diag S i a
    obtain ⟨m,y,rfl⟩ := all_diag S i c
    rw [List.map_cons,List.map_cons,List.map_nil,raw_pair] at hb
    exact (encode_typed S i i _ _ b (Finsupp.support_smul hb)).1

#print axioms diff
#print axioms mult
#print axioms raw
#print axioms Cut
#print axioms diag
#print axioms asUnit
#print axioms all_diag
#print axioms raw_single
#print axioms raw_pair
#print axioms raw_closed
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
