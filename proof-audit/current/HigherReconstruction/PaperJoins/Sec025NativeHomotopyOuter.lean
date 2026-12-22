import HigherReconstruction.PaperJoins.Sec025NativeHomotopyNil

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
open PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open HigherReconstruction.Characteristic.DiagonalBar.Paint.MonoObject
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

open scoped TensorProduct

private theorem nativeEvenSignWord21 (g : A → ℤ) (l : List A) :
    signOp g (-2) (word l : Words k A) = word l := by
  have hp : (-2:ℤ) * degree g l = -degree g l + -degree g l := by ring
  have hs : koszulSign k ((-2:ℤ) * degree g l) = 1 := by
    rw [hp,koszulSign_add,sign_square]
  rw [signOp_word,hs,one_smul]

/-- Use the present deconcatenation, not a second enumeration of cuts. -/
private theorem nativeProjectedSplits21 (F G : Op k A) (w : List A) :
    (TensorProduct.map (corestrict (k:=k) (A:=A)) (corestrict (k:=k) (A:=A)))
      (TensorProduct.map F G (deconcat (word w))) =
    ((splits w).map (fun lr =>
      corestrict (F (word lr.1)) ⊗ₜ[k] corestrict (G (word lr.2)))).sum := by
  rw [deconcat_word]
  generalize (splits w) = vs
  induction vs with
  | nil => simp
  | cons a vs ih =>
    rcases a with ⟨l,r⟩
    simp only [List.map_cons,List.sum_cons,map_add,TensorProduct.map_tmul,ih]

/-- The possible second-letter output of the actual native primitive.
On the first sum the original suffix must have length 1; on the second
the untouched original prefix must have length 1. The two ends matter
at arity one and disappear at arity zero. -/
theorem nativeHomotopyTwoLetter21 (h : TermsAt (Table.single U) (-1)) (w : List A) :
    (TensorProduct.map (corestrict (k:=k) (A:=A)) (corestrict (k:=k) (A:=A)))
      (deconcat (N.nativeHomotopyOp21 h (word w))) =
    ((splits w).map (fun lr =>
      (-N.nativeHomotopyLetter21 h lr.1) ⊗ₜ[k] corestrict (word lr.2))).sum +
    ((splits w).map (fun lr =>
      corestrict (word lr.1) ⊗ₜ[k] (-N.nativeHomotopyLetter21 h lr.2))).sum := by
  have rd (l : List A) : corestrict (N.nativeHomotopyOp21 h (word l)) =
    -N.nativeHomotopyLetter21 h l := congrFun (N.read_nativeHomotopyOp21 h) l
  rw [(N.nativeHomotopyOp_form21 h).2.apply,map_add,nativeProjectedSplits21,
       nativeProjectedSplits21]
  simp only [LinearMap.id_apply,nativeEvenSignWord21,rd]

private abbrev nativeAtom25 (a : A) : Letters k A := Finsupp.single a 1

/-- A split with untouched suffix can survive only at the last letter. -/
private theorem nativeSelectLast25 (f : List A → Letters k A) (l : List A) (b : A) :
    ((splits (l++[b])).map (fun lr =>
      f lr.1 ⊗ₜ[k] ((corestrict (k:=k) (A:=A)) (word lr.2 : Words k A)))).sum = f l ⊗ₜ[k] nativeAtom25 (k:=k) b := by
  induction l generalizing f with
  | nil => simp [splits,corestrict_word,nativeAtom25]
  | cons a l ih =>
    have hz : corestrict (word (a::(l++[b])) : Words k A) = 0 := by
      cases l <;> simp [corestrict_word]
    simp only [List.cons_append,splits,List.map_cons,List.sum_cons,hz,
      TensorProduct.tmul_zero,zero_add,List.map_map]
    exact ih (fun s => f (a::s))

/-- A split with untouched prefix can survive only at the first letter. -/
private theorem nativeSelectFirst25 (f : List A → Letters k A) (a : A) (r : List A) :
    ((splits (a::r)).map (fun lr =>
      ((corestrict (k:=k) (A:=A)) (word lr.1 : Words k A)) ⊗ₜ[k] f lr.2)).sum = nativeAtom25 (k:=k) a ⊗ₜ[k] f r := by
  cases r with
  | nil => simp [splits,corestrict_word,nativeAtom25]
  | cons b r =>
    simp [splits,corestrict_word,nativeAtom25,Function.comp_def,List.map_map]

private def nativeLayerTwo25 : Words k A →ₗ[k] (Letters k A ⊗[k] Letters k A) :=
  (TensorProduct.map corestrict corestrict).comp deconcat

private theorem nativeLayerTwo_cons25 (a : A) (r : List A) :
    nativeLayerTwo25 (word (a::r) : Words k A) =
      nativeAtom25 (k:=k) a ⊗ₜ[k] corestrict (word r) := by
  change (TensorProduct.map corestrict corestrict) (deconcat (word (a::r))) = _
  have h := nativeProjectedSplits21 (LinearMap.id : Op k A) (LinearMap.id : Op k A) (a::r)
  simp only [TensorProduct.map_id,LinearMap.id_apply] at h
  exact h.trans (nativeSelectFirst25 (k:=k) (fun s => (corestrict (k:=k) (A:=A)) (word s)) a r)

private def nativeLetterParity25 (g : A → ℤ) : Letters k A →ₗ[k] Letters k A :=
  corestrict.comp ((signOp g 1).comp letter)

private theorem nativeLetterParity_grade25 {i : ℤ} {a : Letters k A} (ha : Grade g i a) :
    nativeLetterParity25 g a = koszulSign k i • a := by
  change corestrict (signOp g 1 (letter a)) = _
  rw [signOp_grade 1 (letter_grade ha),one_mul,map_smul,cogenerator]

private def nativeBimultiply25 (D : RawDG k g) :
    (Letters k A ⊗[k] Letters k A) →ₗ[k] Letters k A :=
  TensorProduct.lift (D.mul.comp (nativeLetterParity25 g))

/-- Absolute raw DG data: the cogenerator read of b on any input needs only
its one- and two-letter layers. No Hochschild law is an extra hypothesis. -/
private theorem nativeSparseRaw25 (D : RawDG k g) :
    (corestrict (k:=k) (A:=A)).comp D.b =
      (-D.d).comp corestrict + (nativeBimultiply25 D).comp nativeLayerTwo25 := by
  apply ext_word
  intro w
  change corestrict (D.b (word w)) =
    -D.d (corestrict (word w)) + nativeBimultiply25 D (nativeLayerTwo25 (word w))
  rw [show corestrict (D.b (word w)) = D.m w from congrFun D.b_read w]
  cases w with
  | nil =>
    simp [RawDG.m,nativeLayerTwo25,deconcat_word,splits,corestrict_word]
  | cons a r =>
    rw [nativeLayerTwo_cons25]
    cases r with
    | nil => simp [RawDG.m,corestrict_word,nativeAtom25]
    | cons b r =>
      cases r with
      | nil =>
        have hs (c : k) :
            c • D.mul (Finsupp.single a 1) (Finsupp.single b 1) =
            D.mul (Finsupp.single a c) (Finsupp.single b 1) := by
          have hs₁ : c • (Finsupp.single a (1:k) : Letters k A) = Finsupp.single a c := by
            rw [Finsupp.smul_single',mul_one]
          calc
            c • D.mul (Finsupp.single a 1) (Finsupp.single b 1) =
                (c • D.mul (Finsupp.single a 1)) (Finsupp.single b 1) := rfl
            _ = D.mul (c • (Finsupp.single a 1 : Letters k A)) (Finsupp.single b 1) := by
              rw [D.mul.map_smul]
            _ = _ := congrArg (fun x => D.mul x (Finsupp.single b 1)) hs₁
        simpa [RawDG.m,nativeBimultiply25,corestrict_word,nativeAtom25,
          nativeLetterParity_grade25 (atom_grade g a)] using hs (koszulSign k (g a))
      | cons c r => simp [RawDG.m,corestrict_word]

private theorem nativeShiftMinusTwoSign25 (i : ℤ) :
    koszulSign k (i+(-2)) = koszulSign k i := by
  have h2 : koszulSign k (-2) = 1 := by
    rw [show (-2:ℤ) = (-1)+(-1) by decide,koszulSign_add,sign_square]
  rw [koszulSign_add,h2,mul_one]

/-- Equation 2 at every nonempty original word, given only its two
ordinary list readings a::r = l++[b]. At length 1 both end terms survive. -/
theorem nativeOutputFirstLast25 (h : TermsAt (Table.single U) (-1))
    (a b : A) (l r : List A) (ends : a::r = l++[b]) :
    corestrict (D.b (N.nativeHomotopyOp21 h (word (a::r)))) =
      D.d (N.nativeHomotopyLetter21 h (a::r)) -
      koszulSign k (g a) • D.mul (nativeAtom25 (k:=k) a) (N.nativeHomotopyLetter21 h r) -
      koszulSign k (degree g l) • D.mul (N.nativeHomotopyLetter21 h l) (nativeAtom25 (k:=k) b) := by
  let f := N.nativeHomotopyLetter21 h
  let H := N.nativeHomotopyOp21 h
  have hs : nativeLayerTwo25 (H (word (a::r))) =
       (-f l) ⊗ₜ[k] nativeAtom25 (k:=k) b + nativeAtom25 (k:=k) a ⊗ₜ[k] (-f r) := by
    have q := N.nativeHomotopyTwoLetter21 h (a::r)
    change nativeLayerTwo25 (H (word (a::r))) =
      ((splits (a::r)).map (fun lr => (-f lr.1) ⊗ₜ[k] corestrict (word lr.2))).sum +
      ((splits (a::r)).map (fun lr => corestrict (word lr.1) ⊗ₜ[k] (-f lr.2))).sum at q
    have s1 := nativeSelectLast25 (k:=k) (fun v => -f v) l b
    rw [← ends] at s1
    rw [s1,nativeSelectFirst25 (k:=k) (fun v : List A => -f v) a r] at q
    exact q
  have hr : corestrict (H (word (a::r))) = -f (a::r) :=
    congrFun (N.read_nativeHomotopyOp21 h) _
  have hp : nativeLetterParity25 g (f l) = koszulSign k (degree g l) • f l := by
    have fg : Grade g (degree g l+(-2)) (f l) := N.nativeHomotopyArrayGraded21 h l
    rw [nativeLetterParity_grade25 fg,nativeShiftMinusTwoSign25]
  have ha : nativeLetterParity25 g (nativeAtom25 (k:=k) a) =
      koszulSign k (g a) • nativeAtom25 (k:=k) a := nativeLetterParity_grade25 (atom_grade g a)
  have raw := LinearMap.congr_fun (nativeSparseRaw25 D) (H (word (a::r)))
  change corestrict (D.b (H (word (a::r)))) = -D.d (corestrict (H (word (a::r)))) +
      nativeBimultiply25 D (nativeLayerTwo25 (H (word (a::r)))) at raw
  change corestrict (D.b (H (word (a::r)))) =
    D.d (f (a::r)) - koszulSign k (g a) • D.mul (nativeAtom25 (k:=k) a) (f r) -
      koszulSign k (degree g l) • D.mul (f l) (nativeAtom25 (k:=k) b)
  rw [raw,hr,hs,map_add]
  simp only [nativeBimultiply25,TensorProduct.lift.tmul,LinearMap.comp_apply,
    map_neg,hp,ha,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,neg_neg]
  abel

#print axioms nativeHomotopyTwoLetter21
#print axioms nativeOutputFirstLast25
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
