import HigherReconstruction.OddRoofDRFormsPure

/-! The actual Ω extension of the even Taylor map in arity one, cut at
an arbitrary weight m and fed an input in an arbitrary positive tail.
The output is the very chain map occurring in DR (2.25) tensored with
the unchanged form. There is no replacement unary map. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped TensorProduct

private theorem unaryOmegaAtom31 {k B : Type} [Field k] [AddCommGroup B] [Module k B]
    {n : ℕ} (p a : ℤ) (z : B) (w : Forms k n) :
    HRForms.atom (fun _ : Fin 1 => p) (fun _ : Fin 1 => a) z (fun _ => w) =
      z ⊗ₜ[k] w := by
  have hsign : HRForms.crossing (fun _ : Fin 1 => p) (fun _ : Fin 1 => a) = 0 := by
    simp only [HRForms.crossing,HRForms.post,Fin.sum_univ_one,lt_irrefl,if_false,mul_zero]
  rw [HRForms.atom, hsign, List.ofFn_const]
  simp [Weight.χ]

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n : ℕ} {p e r : ℤ}

def unaryTailOutput31 (T : Series P W) (hq : Cut.TailQuasi P W T.first) (hr : 1 ≤ r)
    (x : Weight.space k I W (p+1) r) :
    Pos P .even (W:ℤ) ((∑ _ : Fin 1, p)+1) := by
  let y := (Stage.first T hr hq).app p x
  have hm : y.val ∈ tail P .even (W:ℤ) r (p+1) := y.property
  refine ⟨y.val,?_⟩
  simpa only [Fin.sum_univ_one] using tail_mono P hr hm

theorem completedUnaryRow_tailFirst31 (T : Series P W) (hq : Cut.TailQuasi P W T.first)
    (hr : 1 ≤ r) (x : Weight.space k I W (p+1) r) (a : piece k n e) (m : ℕ) :
    let d : Fin 1 → ℤ := fun _ => p
    let eta : Fin 1 → ℤ := fun _ => e
    let F := coded T d (by decide)
    let z : Weight.Pos k I W (p+1) := ⟨x.val, Weight.space_mono hr x.property⟩
    (F.complete d eta n (fun i => (F.source i).pureSection
      (fun b => Weight.window k I W (p+1) b z) (fun _ _ _ => rfl) a)).val m =
    ((layer P .even (W:ℤ) ((∑ i, d i)+1) m).mkQ (unaryTailOutput31 T hq hr x)) ⊗ₜ[k] a.val := by
  let d : Fin 1 → ℤ := fun _ => p
  let eta : Fin 1 → ℤ := fun _ => e
  let z : Weight.Pos k I W (p+1) := ⟨x.val, Weight.space_mono hr x.property⟩
  have hy : positive T d (by decide : 0 < (1 : ℕ)) (fun _ => z) =
      unaryTailOutput31 T hq hr x := by
    apply Subtype.ext
    exact (positive_eval T d (by decide : 0 < (1 : ℕ)) (fun _ => z)).trans
      ((congrArg (eval T) (List.ofFn_const 1 (p,x.val))).trans rfl)
  have hcut : outCut T d (by decide : 0 < (1 : ℕ)) m (fun _ => z) =
      (layer P .even (W:ℤ) ((∑ i, d i)+1) m).mkQ (unaryTailOutput31 T hq hr x) :=
    congrArg (layer P .even (W:ℤ) ((∑ i, d i)+1) m).mkQ hy
  have eq := completed_pure T d eta (by decide : 0 < (1 : ℕ)) (fun _ => z) (fun _ => a) m
  dsimp only at eq
  rw [hcut] at eq
  exact eq.trans (unaryOmegaAtom31 p e _ a.val)

#print axioms completedUnaryRow_tailFirst31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
