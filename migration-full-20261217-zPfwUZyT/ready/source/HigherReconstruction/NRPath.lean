import HigherReconstruction.NRModel

/-!
# Good truncation of an arbitrary strict dg path; naturality in all surviving degrees
-/
noncomputable section
namespace HigherReconstruction.PCDual.Handoff
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.HHPrimitive
open HigherReconstruction.PeifferBar
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.HHBarMap.DGSide
open Ordinary GZ.Jacobi
open scoped Classical
universe u
variable {k : Type u} [Field k] {S T U : DG k}

variable {X Y : COS.AlgebraDG k}

def readUpper (X : COS.AlgebraDG k) (i : ℤ) (hi : i ≤ 0) :
    (whole (upper X).gr).H i ≃ₗ[k] COS.H X i :=
  (coho (upper X) i).trans (X.inclEquiv i hi)

theorem step_comm (f : COS.Edge X Y) (i : ℤ) (hi : i ≤ 0) (a : (whole (upper X).gr).H i) :
    readUpper Y i hi ((step f).equiv i a) = f.equiv i (readUpper X i hi a) := by
  have he : coho (upper Y) i ((step f).equiv i a) = f.tau.equiv i (coho (upper X) i a) :=
    (reverse_comm (S:=upper X) (T:=upper Y) f.tau i a).symm
  rw [readUpper,readUpper,LinearEquiv.trans_apply,LinearEquiv.trans_apply,he]
  exact f.tau_natural i (coho (upper X) i a)

def pieces : {X Y : COS.AlgebraDG k} → COS.Zigzag X Y → DG.Zigzag (upper X) (upper Y)
  | _,_,.nil X => .nil (upper X)
  | _,_,.fwd p f => .fwd (pieces p) (step f)
  | _,_,.bwd p f => .bwd (pieces p) (step f)

theorem pieces_comm (p : COS.Zigzag X Y) (i : ℤ) (hi : i ≤ 0) (a : (whole (upper X).gr).H i) :
    readUpper Y i hi ((pieces p).equiv i a) = p.equiv i (readUpper X i hi a) := by
  induction p with
  | nil => rw [pieces,DG.Zigzag.equiv,COS.Zigzag.equiv_nil]; rfl
  | fwd p f ih =>
    rw [pieces,DG.Zigzag.equiv,COS.Zigzag.equiv_fwd,LinearEquiv.trans_apply,
      LinearEquiv.trans_apply,step_comm,ih]
  | bwd p f ih =>
    rw [pieces,DG.Zigzag.equiv,COS.Zigzag.equiv_bwd,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
    apply (f.equiv i).injective
    rw [LinearEquiv.apply_symm_apply,←step_comm,LinearEquiv.apply_symm_apply,ih]

theorem paste (p : DG.Zigzag S T) (q : DG.Zigzag T U) (i : ℤ) :
    (p.concat q).equiv i = (p.equiv i).trans (q.equiv i) := by
  induction q with
  | nil => rw [DG.Zigzag.concat,DG.Zigzag.equiv];rfl
  | fwd q f ih => rw [DG.Zigzag.concat,DG.Zigzag.equiv,DG.Zigzag.equiv,ih];rfl
  | bwd q f ih => rw [DG.Zigzag.concat,DG.Zigzag.equiv,DG.Zigzag.equiv,ih];rfl

def entry (S : DG k) : DG.Arrow (upper (obj S)) S :=
  reverseEdge (S:=upper (obj S)) (T:=S) (into S)

theorem entry_comm (S : DG k) (i : ℤ) (hi : i ≤ 0) (a : (whole (upper (obj S)).gr).H i) :
    coho S i ((entry S).equiv i a) = readUpper (obj S) i hi a :=
  (reverse_comm (S:=upper (obj S)) (T:=S) (into S) i a).symm

def trim (p : COS.Zigzag (obj S) (obj T)) : DG.Zigzag S T :=
  (((DG.Zigzag.nil S).bwd (entry S)).concat (pieces p)).fwd (entry T)

theorem trim_comm (p : COS.Zigzag (obj S) (obj T)) (i : ℤ) (hi : i ≤ 0)
    (a : (whole S.gr).H i) :
    coho T i ((trim p).equiv i a) = p.equiv i (coho S i a) := by
  obtain ⟨x,rfl⟩ := ((entry S).equiv i).surjective a
  rw [trim,DG.Zigzag.equiv,paste,DG.Zigzag.equiv,DG.Zigzag.equiv]
  simp only [LinearEquiv.trans_apply,LinearEquiv.refl_apply,LinearEquiv.symm_apply_apply,
    entry_comm T i hi,entry_comm S i hi,pieces_comm]

#print axioms pieces_comm
#print axioms trim_comm
end HigherReconstruction.PCDual.Handoff
