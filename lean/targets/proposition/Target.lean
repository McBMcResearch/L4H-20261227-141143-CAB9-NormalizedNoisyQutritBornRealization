import Mathlib

open scoped BigOperators

/-- Numerators of the publisher's Table 7 over the common denominator 144.
The arguments are the state visibility p and the measurement visibility u. -/
def routTable7Numerator (p u : ℝ) : Fin 5 → Fin 5 → ℝ :=
  let l := p * u
  let q := p * u ^ 2
  ![ ![16 - 16*q, 8 + 4*q, 8 + 4*q, 8 + 4*l + 12*q, 8 - 4*l - 4*q],
     ![8 + 4*q, 4 - 4*q, 4 + 2*q, 4 + 2*l - 3*q, 4 - 2*l + q],
     ![8 + 4*q, 4 + 2*q, 4 - 4*q, 4 + 2*l - 3*q, 4 - 2*l + q],
     ![8 + 4*l + 12*q, 4 + 2*l - 3*q, 4 + 2*l - 3*q, 4 + 4*l - 8*q, 4 + 2*q],
     ![8 - 4*l - 4*q, 4 - 2*l + q, 4 - 2*l + q, 4 + 2*q, 4 - 4*l] ]

noncomputable def routTable7 (p u : ℝ) (a b : Fin 5) : ℝ :=
  routTable7Numerator p u a b / 144

/-- The independent transcription of arXiv v2 Eq. (38), with denominator 48. -/
def routEquation38Numerator : Fin 5 → Fin 5 → ℝ :=
  ![ ![0, 4, 4, 8, 0],
     ![4, 0, 2, 1, 1],
     ![4, 2, 0, 1, 1],
     ![8, 1, 1, 0, 2],
     ![0, 1, 1, 2, 0] ]

noncomputable def routEquation38 (a b : Fin 5) : ℝ :=
  routEquation38Numerator a b / 48

open scoped BigOperators Kronecker ComplexOrder

abbrev RoutQutrit := Fin 3
abbrev RoutBipartite := RoutQutrit × RoutQutrit

/-- The six signed computational-basis coefficients before normalization. -/
def routSourceAmplitude (i : RoutBipartite) : ℂ :=
  (![![0, 1, 1], ![1, 0, 1], ![1, -1, 0]] : Fin 3 → Fin 3 → ℂ) i.1 i.2

/-- The pure projector uses the unit ket printed in v2 on PDF page 26. -/
noncomputable def routSourceState (p : ℝ) : Matrix RoutBipartite RoutBipartite ℂ :=
  (p / 6) • Matrix.vecMulVec routSourceAmplitude (star routSourceAmplitude) +
    ((1 - p) / 9) • 1

/-- Unscaled rays for the five effects in v2 Theorem 13. -/
def routSourceRay (a : Fin 5) : RoutQutrit → ℂ :=
  (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, -1]] :
    Fin 5 → Fin 3 → ℂ) a

noncomputable def routSourceRayWeight (a : Fin 5) : ℝ :=
  (![1, 1 / 2, 1 / 2, 1 / 4, 1 / 4] : Fin 5 → ℝ) a

noncomputable def routSourceEffect (a : Fin 5) : Matrix RoutQutrit RoutQutrit ℂ :=
  routSourceRayWeight a • Matrix.vecMulVec (routSourceRay a) (star (routSourceRay a))

noncomputable def routSourceNoisyEffect (u : ℝ) (a : Fin 5) : Matrix RoutQutrit RoutQutrit ℂ :=
  u • routSourceEffect a + ((1 - u) * (routSourceEffect a).trace.re / 3) • 1

noncomputable def routSourceBorn (p u : ℝ) (a b : Fin 5) : ℂ :=
  ((routSourceNoisyEffect u a ⊗ₖ routSourceNoisyEffect u b) * routSourceState p).trace

/-- Simulation by classical post-processing of one qutrit PVM, as in v2 Definition 1. -/
def routSourceSinglePVM (E : Fin 5 → Matrix RoutQutrit RoutQutrit ℂ) : Prop :=
  ∃ (F : Fin 3 → Matrix RoutQutrit RoutQutrit ℂ) (s : Fin 5 → Fin 3 → ℝ),
    (∀ i, (F i).PosSemidef) ∧ (∑ i, F i) = 1 ∧
    (∀ i j, F i * F j = if i = j then F i else 0) ∧
    (∀ a i, 0 ≤ s a i) ∧ (∀ i, (∑ a, s a i) = 1) ∧
    ∀ a, E a = ∑ i, s a i • F i

/-- The normalized physical experiment for the full closed visibility square. -/
def routNormalizedBornClaim : Prop :=
  (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (routSourceState p).PosSemidef ∧ (routSourceState p).trace = 1) ∧
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    (∀ a, (routSourceNoisyEffect u a).PosSemidef) ∧ (∑ a, routSourceNoisyEffect u a) = 1) ∧
  (∀ (p u : ℝ) (a b : Fin 5), routSourceBorn p u a b = (routTable7 p u a b : ℂ)) ∧
  (∀ u : ℝ, 0 < u → u ≤ 1 → ¬ routSourceSinglePVM (routSourceNoisyEffect u))

def wishpool_target_prop : Prop := routNormalizedBornClaim
