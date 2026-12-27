# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Normalized noisy qutrit Born realization

## Original statement

    With the unit ket from page 26 and the five source effects, the normalized noisy state and the same trace-weighted noisy POVM on both qutrits give all entries of Table VII. The state is positive with trace one and the five effects are positive and sum to the identity throughout the closed visibility square. At every positive measurement visibility in that square the POVM is outside single-PVM postprocessing. The entrywise identity is a polynomial equality in both real parameters.

## Source or original work

    Rout, Bhattacharya and Horodecki state the noisy construction in the second arXiv version. The unit ket appears earlier in that edition and in Sumit Rout's thesis. The corrected closed-square proposition is independently verified in the inventory and its Lean audit.

## Definitions and assumptions

    Use the six-amplitude normalized ket printed on page 26 and the five effects displayed in the proof of Theorem 13. State white noise is normalized and measurement noise uses the trace of each effect. Both sides use the same measurement.
