import HigherReconstruction.HHPeriodPresentation
import HigherReconstruction.BarMarked

/-!
The signed automorphism on an actual Hom complex. Hom elements can be
inhomogeneous, so the sign cannot be evaluated at a single guessed degree.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]

variable {T : Type u} [AddCommGroup T] [Module k T]
  {p : ℤ → Submodule k T} (h : DirectSum.IsInternal p)

theorem all_weights (x : T) (D : T → Prop) (on : ∀ i a, a ∈ p i → D a)
    (zero : D 0) (add : ∀ a b, D a → D b → D (a+b))
    (direct : DirectSum.IsInternal p) : D x :=
  Submodule.iSup_induction p (motive:=D) (show x ∈ ⨆ i, p i by
    rw [direct.submodule_iSup_eq_top];exact Submodule.mem_top) on zero add

def diagonal (r : ℤ → k) : Module.End k T :=
  (DirectSum.toModule k ℤ T fun i => r i • (p i).subtype).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap p) h).symm.toLinearMap

theorem diagonal_at (r : ℤ → k) {i : ℤ} {x : T} (hx : x ∈ p i) :
    diagonal h r x = r i • x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap p) h
  let y : p i := ⟨x,hx⟩
  let w := DirectSum.lof k ℤ (fun j => p j) i y
  have z : e w = x := DirectSum.coeLinearMap_of p i y
  change DirectSum.toModule k ℤ T _ (e.symm x) = _
  conv_lhs => rw [←z,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  rfl

variable (B : DG k C) {X Y Z : O}

def sign (X Y : O) : Module.End k (B.chain.raw.Hom X Y) :=
  diagonal (B.chain.internal X Y) (koszulSign k)

theorem at_sign {i : ℤ} {x : B.chain.raw.Hom X Y} (hx : x ∈ B.chain.raw.W X Y i) :
    sign B X Y x = koszulSign k i • x :=
  diagonal_at (B.chain.internal X Y) (koszulSign k) (i:=i) hx

theorem sign_id (X : O) : sign B X X (B.chain.raw.one X) = B.chain.raw.one X := by
  rw [at_sign B (B.chain.raw.one_mem X)]
  simp [koszulSign]

theorem sign_mul (x : B.chain.raw.Hom X Y) (y : B.chain.raw.Hom Y Z) :
    sign B X Z (B.chain.raw.mul x y) = B.chain.raw.mul (sign B X Y x) (sign B Y Z y) := by
  refine all_weights (p:=B.chain.raw.space k X Y) x
    (fun a => sign B X Z (B.chain.raw.mul a y) = B.chain.raw.mul (sign B X Y a) (sign B Y Z y))
    ?_ ?_ ?_ (B.chain.internal X Y)
  · intro i a ha
    refine all_weights (p:=B.chain.raw.space k Y Z) y
      (fun b => sign B X Z (B.chain.raw.mul a b) = B.chain.raw.mul (sign B X Y a) (sign B Y Z b))
      ?_ ?_ ?_ (B.chain.internal Y Z)
    · intro j b hb
      have ha' : a ∈ B.chain.raw.W X Y i := ha
      have hb' : b ∈ B.chain.raw.W Y Z j := hb
      rw [at_sign B (B.chain.raw.mul_mem ha' hb'),at_sign B ha',at_sign B hb',
        BarMarked.koszulSign_add, smul_left,smul_right,smul_smul]
    · dsimp only;rw [B.chain.raw.mul_zero,map_zero,map_zero,B.chain.raw.mul_zero]
    · intro b c hb hc;rw [B.chain.raw.mul_add,map_add,hb,hc,map_add,B.chain.raw.mul_add]
  · dsimp only;rw [B.chain.raw.zero_mul,map_zero,map_zero,B.chain.raw.zero_mul]
  · intro a b ha hb;rw [B.chain.raw.add_mul,map_add,ha,hb,map_add,B.chain.raw.add_mul]

#print axioms sign_mul
end HigherReconstruction.Periodic.Cat.DG.Interval
