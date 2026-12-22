import HigherReconstruction.DiagonalBRTVActualKoszulFiniteApproxStep31

/-! Finite descending approximation of any original bounded strict
K complex. There is no infinite completion: for any specified
cutoff, finitely many actual strict cell attachments remove the
cone cohomology in every required degree above that cutoff. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

private theorem nativeKoszulNullPlainCellSubsingleton31 (q i : ℤ) :
    Subsingleton ((nativeKoszulPlainCell31 (k:=k) (I:=I) q 0).cochain.X i) := by
  change Subsingleton (Fin (if i=q then 0 else 0) → P k I)
  rw [ite_self]
  exact ⟨fun x y => funext fun j => Fin.elim0 j⟩

private theorem nativeKoszulNullCellSubsingleton31 (q i : ℤ) :
    Subsingleton ((nativeKoszulCell31 (F:=F) q 0).base.cochain.X i) := by
  letI := nativeKoszulNullPlainCellSubsingleton31 (k:=k) (I:=I) q i
  letI := nativeKoszulNullPlainCellSubsingleton31 (k:=k) (I:=I) q (i+1)
  change Subsingleton ((nativeKoszulPlainCell31 (k:=k) (I:=I) q 0).cochain.X i ×
    (nativeKoszulPlainCell31 (k:=k) (I:=I) q 0).cochain.X (i+1))
  infer_instance

theorem nativeKoszulFiniteApproxAbove31 [IsDomain (P k I)] [IsNoetherianRing (P k I)]
    (hF : F ≠ 0) (B : KoszulBounded31 F) (a : ℤ) :
    ∃ A : KoszulBounded31 F, ∃ f : A ⟶ B, Cover (nativeKoszulReductionProjectionP31 A) ∧
      ∀ n : ℤ, a ≤ n → NativeKoszulCohZeroAt31 (nativeKoszulCone31 f) n := by
  let start := max a B.base.upper
  have hs : a ≤ start := le_max_left _ _
  have hu : B.base.upper ≤ start := le_max_right _ _
  have loop (m : ℕ) :
      ∃ A : KoszulBounded31 F, ∃ f : A ⟶ B, Cover (nativeKoszulReductionProjectionP31 A) ∧
        ∀ n : ℤ, start - (m:ℤ) ≤ n → NativeKoszulCohZeroAt31 (nativeKoszulCone31 f) n := by
    induction m with
    | zero =>
      let O := nativeKoszulCell31 (F:=F) 0 0
      let f := nativeKoszulZero31 (A:=O) (B:=B)
      refine ⟨O,f,nativeKoszulCell_reductionCover31 hF 0 0,?_⟩
      intro n hn x _
      haveI : Subsingleton (B.base.cochain.X (n+1)) := B.base.outside (n+1) (.inr (by omega))
      haveI : Subsingleton (O.base.cochain.X (n+1+1)) :=
        nativeKoszulNullCellSubsingleton31 (F:=F) 0 (n+1+1)
      have h : x = 0 := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      exact ⟨0,(map_zero _).trans h.symm⟩
    | succ m ih =>
      obtain ⟨A,f,hf,hHigh⟩ := ih
      exact nativeKoszulFiniteApproxStep31 hF f (start - ((m+1:ℕ):ℤ)) hf
        (fun j hj => hHigh j (by omega))
  have hcut : start - ((start-a).toNat:ℤ) = a := by omega
  have h := loop (start-a).toNat
  rw [hcut] at h
  exact h

#print axioms nativeKoszulFiniteApproxAbove31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
