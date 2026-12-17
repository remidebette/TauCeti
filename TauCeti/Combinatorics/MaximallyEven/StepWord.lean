/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MaximallyEven.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The step word of a maximally even set is a lower mechanical word

The step word of a maximally even subset `A` of `ZMod c`, the sequence of differences of
consecutive elements read upwards, is the lower mechanical word of slope `c / |A|`:
`stepWord A n = ⌊(n + 1) c / |A| + ρ⌋ - ⌊n c / |A| + ρ⌋` for some real intercept `ρ`. For the C
major scale from `0`, the step word is `2212221` repeated, with `ρ = 5 / 7`.

## Main definitions

* `TauCeti.MaximallyEven.lowerMechanical`: the lower mechanical word of slope `α` and intercept
  `ρ`, `n ↦ ⌊(n + 1) α + ρ⌋ - ⌊n α + ρ⌋`.

## Main results

* `TauCeti.MaximallyEven.IsMaximallyEven.exists_stepWord_eq_lowerMechanical`: the step word of a
  maximally even set is a lower mechanical word of slope `c / |A|`.

## Proof

By `TauCeti.MaximallyEven.IsMaximallyEven.exists_noteSeq_eq`, `noteSeq A i = ⌊(c i + M) / |A|⌋`
for an integer `M`, so the steps are those of the lower mechanical word with `ρ = M / |A|`.

## References

* E. Amiot, *Gammes bien réparties et transformée de Fourier discrète*, arXiv:math/0604210
  (2006): the proof of Theorem 11, computing the steps as `⌊(k + 1) c / d⌋ - ⌊k c / d⌋`.
* E. D. Demaine, F. Gomez-Martin, H. Meijer, D. Rappaport, P. Taslakian, G. T. Toussaint,
  T. Winograd, D. R. Wood, *The distance geometry of music*, Comput. Geom. 42 (2009) 429–454,
  arXiv:0705.4085: Theorem 4.1, property (⋆⋆).
-/

@[expose] public section

namespace TauCeti.MaximallyEven

open Finset

/-- The lower mechanical word of slope `α` and intercept `ρ`:
`n ↦ ⌊(n + 1) α + ρ⌋ - ⌊n α + ρ⌋`. -/
noncomputable def lowerMechanical (α ρ : ℝ) (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋

variable {c : ℕ}

/-- **The step word of a maximally even set is lower mechanical** (Amiot, proof of Theorem 11).
For a maximally even `A ⊆ ZMod c`, `stepWord A = lowerMechanical (c / |A|) ρ` for some real `ρ`.
This is the direction (1 ⇒ 3) of the roadmap's equivalence between maximal evenness, balance of
the step word, and the step word being lower mechanical. -/
theorem IsMaximallyEven.exists_stepWord_eq_lowerMechanical {A : Finset (ZMod c)}
    (hme : IsMaximallyEven A) : ∃ ρ : ℝ, stepWord A = lowerMechanical ((c : ℝ) / A.card) ρ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, funext fun n => by simp [stepWord, lowerMechanical, noteSeq]⟩
  obtain ⟨M, hM⟩ := hme.exists_noteSeq_eq hne
  refine ⟨M / A.card, funext fun n => ?_⟩
  have key : ∀ x : ℕ, ⌊(x : ℝ) * ((c : ℝ) / A.card) + M / A.card⌋ = ((c : ℤ) * x + M) / A.card := by
    intro x
    rw [show (x : ℝ) * ((c : ℝ) / A.card) + M / A.card =
        (((((c : ℤ) * x + M : ℤ) : ℚ) / (A.card : ℚ) : ℚ) : ℝ) by push_cast; ring,
      Rat.floor_cast, Rat.floor_intCast_div_natCast]
  have h1 := key (n + 1)
  push_cast at h1
  unfold stepWord lowerMechanical
  rw [hM, hM, h1, key n]
  push_cast
  rfl

end TauCeti.MaximallyEven
