# Theorem 4.3 (C): Phase 1 relative closure audit

Frozen manuscript Theorem 4.3 (https://hexagonmath.org/2612.05975v1). This is one theorem's internal reasoning closure with explicit external literature inputs, not a full-paper or clean-build certification.

## Statement-to-declaration mapping

- Original negative dg algebras X,Y; algebraically closed field, finite left negative cohomology and all simple-right Ext above d vanish. The finite complete Noetherian local central base on X is transferred to Y by the induced degree-zero marking. The zero H0 branch is separate, as the unit is a boundary, all cohomology vanishes and the simple-pair index is empty.
- `paperFixedPostnikovAllOriginalBranches43` preserves the full given cutoff Taylor equation. The actual pair matrix compares normalized Ext of the same right modules transported along the given algebra map. Finite left cells and the dual/opposite construction (finite_pairLinear and the finite cell lemmas, with Intrinsic.compute) give actual finite-dimensional Ext, not the infinite-dimensional finrank default.
- The head is the actual two-sided radical quotient with both actions restricted by the given map. `paperFixedPostnikovAndOriginalDGAll43` also checks the whole critical bimodule and marked ordinary dg zigzag equivalences using the same source-specific unit.
- The final dg consequence starts with the literal good cutoff zigzag f of the two original quotients, and derives its unique algebra marking, rather than receiving it. Actual Ext matrix OR full critical cohomology bimodule suffices for the existence of an original dg zigzag inducing this map and agreeing on every retained degree. It does not claim equality of roofs or uniqueness of the full lift.

## Explicit external existence inputs

1. Lefevre-Hasegawa (2003), Def. 1.4.1.2, Cor. 1.4.1.4, Prop. 3.2.4.1 and Rem. 3.2.4.2: strictly unital minimal transfer on the two actual homogeneous bases. These are independent original dg algebra inputs, not a cross-side extension or equivalence. The original degree-zero, all-arity comparison and sign conjugation have strict receipts.
2. COS Remark 3.3 and Proposition 3.5: strictly unital enveloping dg algebra of the actual selected source model, ordinary normalized Hom adjunction and quasi-isomorphism of the same unit's first component. All-target native Taylor conversion is established by Sec043OriginalNormalizedHomRecode and Sec043OrdinaryCOS35ToSameNativeUnit, including the zero target. No separate envelope, arbitrary model, full extension or initial marking is passed to the final bare dg consumer.

These inputs do not assert the manuscript's lifting or determination conclusion and are not reconstructed from foundations in Phase 1. The acceptance is relative to these precise inputs and applies to the actual checked types, not merely the axiom listing.

## Permanent receipt

Lean 4.24.0, strict warnings; local source/object compilation and fresh independent imported type observer exited 0.

Source SHA-256: 57c59f42b77d5af5df81f4ffee412e089123f2b600b672e56c88b3a1f64e82ce

Object SHA-256 (not committed): aac91d422cc210ee420a6fbeca909631b93600733a47833d1056dfed4a8b5222

Imported declaration type and axiom observation:

```text
@HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.paperOriginalDgFromItsGoodQuotient43.{u_1} : ∀ {k : Type u_1}
  [inst : Field.{u_1} k] (X Y : HigherReconstruction.HHPrimitive.COS.Negative.{u_1} k) (d : Int) (hd : LE.le.{0} 2 d)
  (f :
    HigherReconstruction.HHPrimitive.COS.Zigzag.{u_1}
      (HigherReconstruction.HHPrimitive.COS.Negative.good.{u_1} X (HSub.hSub.{0, 0, 0} 2 d))
      (HigherReconstruction.HHPrimitive.COS.Negative.good.{u_1} Y (HSub.hSub.{0, 0, 0} 2 d))),
  HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.bareFinitenessAndSimpleBound43.{u_1} X d →
    HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.bareFinitenessAndSimpleBound43.{u_1} Y d →
      HigherReconstruction.HHPrimitive.Block.RootCondition.{u_1} k →
        ∀ (Z : Type u_1) [inst_1 : CommRing.{u_1} Z] [inst_2 : Algebra.{u_1, u_1} k Z]
          [inst_3 : Algebra.{u_1, u_1} Z (HigherReconstruction.HHPrimitive.COS.Negative.Trunc.{u_1} X 0)]
          [IsScalarTower.{u_1, u_1, u_1} k Z (HigherReconstruction.HHPrimitive.COS.Negative.Trunc.{u_1} X 0)]
          [IsNoetherianRing.{u_1} Z]
          [Module.Finite.{u_1, u_1} Z (HigherReconstruction.HHPrimitive.COS.Negative.Trunc.{u_1} X 0)]
          [inst_7 : IsLocalRing.{u_1} Z] [IsAdicComplete.{u_1, u_1} (IsLocalRing.maximalIdeal.{u_1} Z) Z],
          Function.Surjective.{u_1 + 1, u_1 + 1}
              ⇑(algebraMap.{u_1, u_1} k (HasQuotient.Quotient.{u_1, u_1} Z (IsLocalRing.maximalIdeal.{u_1} Z))) →
            HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.bareOriginalPairLiterature43.{u_1} X Y →
              (have θ :=
                  HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalGoodPathMark43.{u_1} X Y
                    (HSub.hSub.{0, 0, 0} 2 d) ⋯ f;
                Or (HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalPairExtMatrix43.{u_1} X Y θ d)
                  (HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.bareFullLayerOnLive43.{u_1} X Y θ
                    (HSub.hSub.{0, 0, 0} 1 d))) →
                have θ :=
                  HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalGoodPathMark43.{u_1} X Y
                    (HSub.hSub.{0, 0, 0} 2 d) ⋯ f;
                ∃ q,
                  And
                    (∀
                      (x :
                        HigherReconstruction.HHPrimitive.COS.H.{u_1}
                          (HigherReconstruction.HHPrimitive.COS.Negative.D.{u_1} X) 0),
                      Eq.{u_1 + 1}
                        ((HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.baseLabel.{u_1} Y)
                          ((HigherReconstruction.HHPrimitive.COS.Zigzag.equiv.{u_1} q 0) x))
                        (θ ((HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.baseLabel.{u_1} X) x)))
                    (∀ (i : Int),
                      LE.le.{0} (HSub.hSub.{0, 0, 0} 2 d) i →
                        LE.le.{0} i 0 →
                          ∀
                            (x :
                              HigherReconstruction.HHPrimitive.COS.H.{u_1}
                                (HigherReconstruction.HHPrimitive.COS.Negative.D.{u_1} X) i),
                            Eq.{u_1 + 1}
                              ((HigherReconstruction.HHPrimitive.COS.Zigzag.equiv.{u_1} f i)
                                ((HigherReconstruction.HHBarMap.DGSide.StrictDG.onH.{u_1}
                                    (HigherReconstruction.HHPrimitive.COS.Negative.projection.{u_1} X
                                      (HSub.hSub.{0, 0, 0} 2 d))
                                    i)
                                  x))
                              ((HigherReconstruction.HHBarMap.DGSide.StrictDG.onH.{u_1}
                                  (HigherReconstruction.HHPrimitive.COS.Negative.projection.{u_1} Y
                                    (HSub.hSub.{0, 0, 0} 2 d))
                                  i)
                                ((HigherReconstruction.HHPrimitive.COS.Zigzag.equiv.{u_1} q i) x)))
'HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.paperOriginalDgFromItsGoodQuotient43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
