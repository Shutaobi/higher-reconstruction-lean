import HigherReconstruction.D5GeoLaurentGrade

/-! The lifted differential has degree one, including negative degrees. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Unroll
open HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
  HigherReconstruction.HHPrimitive.COS
universe u
variable {K W : Type u} [Field K] [Ring W] [Algebra K W]

namespace Data
variable (U : Data K W)

def raw : Poly W →ₗ[K] Poly W :=
  (Finsupp.lsum K (fun i : ℤ => (Finsupp.lsingle (i+1)).comp (U.D i)) :
    (ℤ →₀ W) →ₗ[K] (ℤ →₀ W))

theorem raw_mon (i : ℤ) (x : W) : U.raw (mon K i x) = mon K (i+1) (U.D i x) :=
  Finsupp.lsum_single (S:=K) (fun j : ℤ => (Finsupp.lsingle (j+1)).comp (U.D j)) i x

theorem raw_mem (x : Poly W) (hx : x ∈ U.space) : U.raw x ∈ U.space := by
  refine U.induction (p:=fun a => U.raw a ∈ U.space) hx ?_ ?_ ?_
  · simp only [map_zero, Submodule.zero_mem]
  · intro a b ha hb
    rw [map_add]
    exact U.space.add_mem ha hb
  · intro i a ha
    rw [raw_mon]
    exact U.mon_mem (U.shift ha)

def diff : U.sheets →ₗ[K] U.sheets :=
  (U.raw.comp U.sheets.toSubmodule.subtype).codRestrict U.sheets.toSubmodule
    (fun x => U.raw_mem x.val x.property)

theorem diff_atom (i : ℤ) (a : U.V i) :
    U.diff (U.atom i a) = U.atom (i+1) ⟨U.D i a.val,U.shift a.property⟩ :=
  Subtype.ext (U.raw_mon i a.val)

theorem square (x : U.sheets) : U.diff (U.diff x)=0 := by
  induction x using U.atoms with
  | z => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | single i a =>
    rw [diff_atom,diff_atom]
    exact (congrArg (U.atom _) (Subtype.ext (U.sq a.property) : _ = (0:U.V (i+1+1)))).trans
      (map_zero _)

theorem Leibniz (i : ℤ) (a : U.V i) (y : U.sheets) :
    U.diff (U.atom i a*y)=U.diff (U.atom i a)*y + koszulSign K i • (U.atom i a*U.diff y) := by
  induction y using U.atoms with
  | z => simp
  | add y z hy hz =>
    simp only [mul_add,map_add,smul_add,hy,hz]
    abel
  | single j b =>
    rw [atom_mul,diff_atom,diff_atom,diff_atom,atom_mul,atom_mul]
    apply Subtype.ext
    change mon K (i+j+1) (U.D (i+j) (a.val*b.val)) =
      mon K (i+1+j) (U.D i a.val*b.val) + koszulSign K i • mon K (i+(j+1)) (a.val*U.D j b.val)
    rw [U.rule a.property b.property,show i+1+j=i+j+1 by omega,
      show i+(j+1)=i+j+1 by omega,map_add,map_smul]

def dg : AlgebraDG K where
  T := U.sheets
  W := U.grade
  d := U.diff
  valid := {
    grading := U.internal
    unit := ⟨_,U.atom_one⟩
    product := by
      rintro i j _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨_,(U.atom_mul i j a b).symm⟩
    shift := by
      rintro i _ ⟨a,rfl⟩
      exact ⟨_,(U.diff_atom i a).symm⟩
    square := U.square
    leibniz := by
      rintro i _ ⟨a,rfl⟩
      exact U.Leibniz i a }

end Data

end Unroll
end HigherReconstruction.D5Contact.Formal.Geometry
