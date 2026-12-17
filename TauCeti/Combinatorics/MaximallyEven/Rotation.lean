/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MaximallyEven.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination

/-!
# Maximally even sets: uniqueness up to rotation and the count

Two maximally even subsets of `ZMod c` of the same cardinality are rotations of each other, and
for `d ≤ c` there are exactly `c / gcd(c, d)` maximally even subsets of cardinality `d`.

## Main results

* `TauCeti.MaximallyEven.exists_eq_image_add_of_isMaximallyEven`: **uniqueness up to rotation**.
* `TauCeti.MaximallyEven.ncard_isMaximallyEven`: **the count** `c / gcd(c, d)`.

## Proof

Through the J-representation (`TauCeti.MaximallyEven.isMaximallyEven_iff_exists_jSet`). With
`g = gcd(c, d)` and Bézout's `g = c x + d y`, the sequence `⌊(c i + m) / d⌋` of mode index
`m = g q + r`, `0 ≤ r < g`, is the one of mode index `0`, read `q x` places later and moved up by
`q y` (`TauCeti.MaximallyEven.exists_ediv_eq_ediv_add`): the remainder `r` does not count, since
the remainder of `c i + g q` mod `d` is a multiple of `g`, at most `d - g`. So all the J-sets of a
cardinality are translates of `J = jSet c d 0`. The translation by `c / g` fixes `J`, so the
translates by `0, 1, …, c / g - 1` are all of them; they are distinct because the sum of the
elements of `J + u` is `Σ J + d u`, and `d u ≡ d v (mod c)` forces `u ≡ v (mod c / g)`.

## References

* J. Clough, J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173: Theorems 1.3
  (p. 103) and 1.7 (p. 108) for uniqueness up to rotation, Theorem 1.9 (pp. 113–114) for the
  count.
* E. D. Demaine, F. Gomez-Martin, H. Meijer, D. Rappaport, P. Taslakian, G. T. Toussaint,
  T. Winograd, D. R. Wood, *The distance geometry of music*, Comput. Geom. 42 (2009) 429–454,
  arXiv:0705.4085: Theorem 4.5.
* E. Amiot, *Gammes bien réparties et transformée de Fourier discrète*, arXiv:math/0604210
  (2006): Remark 3.
-/

@[expose] public section

namespace TauCeti.MaximallyEven

open Finset

/-- Every sequence `⌊(c i + m) / d⌋` is the one of mode index `0`, re-indexed and moved up. -/
theorem exists_ediv_eq_ediv_add {c d : ℤ} (hd : 0 < d) (m : ℤ) :
    ∃ t u, ∀ i, (c * i + m) / d = (c * (i + t) + 0) / d + u := by
  set g : ℤ := (Int.gcd c d : ℤ)
  have hbez : g = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab c d
  have hgd : g ∣ d := Int.gcd_dvd_right c d
  have hgc : g ∣ c := Int.gcd_dvd_left c d
  have hg0 : 0 < g := by
    exact Int.natCast_pos.2 (Int.gcd_pos_of_ne_zero_right c hd.ne')
  set x := Int.gcdA c d
  set y := Int.gcdB c d
  refine ⟨m / g * x, m / g * y, fun i => ?_⟩
  -- `m = r + g q`
  have em := Int.emod_add_mul_ediv m g
  have r0 := Int.emod_nonneg m hg0.ne'
  have r1 := Int.emod_lt_of_pos m hg0
  -- `c i + g q = R + d Q`
  have ex := Int.emod_add_mul_ediv (c * i + g * (m / g)) d
  have R0 := Int.emod_nonneg (c * i + g * (m / g)) hd.ne'
  have R1 := Int.emod_lt_of_pos (c * i + g * (m / g)) hd
  -- `R` is a multiple of `g`, so `R + g ≤ d`
  have hgR : g ∣ (c * i + g * (m / g)) % d := by
    rw [show (c * i + g * (m / g)) % d =
      (c * i + g * (m / g)) - d * ((c * i + g * (m / g)) / d) by linear_combination ex]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hgc i) (dvd_mul_right g _))
      (dvd_mul_of_dvd_left hgd _)
  have hR : (c * i + g * (m / g)) % d + g ≤ d := by
    obtain ⟨R', hR'⟩ := hgR
    obtain ⟨d', hd'⟩ := hgd
    have hlt : g * R' < g * d' := by rw [← hR', ← hd']; exact R1
    have : R' < d' := lt_of_mul_lt_mul_left hlt hg0.le
    have := mul_le_mul_of_nonneg_left (show R' + 1 ≤ d' by omega) hg0.le
    linarith
  have hright : (c * i + m) / d = (c * i + g * (m / g)) / d :=
    (Int.ediv_eq_iff_of_pos hd).2 ⟨by linarith, by linarith⟩
  have hid : c * (i + m / g * x) + 0 = (c * i + g * (m / g)) - d * (m / g * y) := by
    linear_combination (-(m / g)) * hbez
  have hleft : (c * (i + m / g * x) + 0) / d = (c * i + g * (m / g)) / d - m / g * y :=
    (Int.ediv_eq_iff_of_pos hd).2 ⟨by rw [hid]; linarith, by rw [hid]; linarith⟩
  rw [hright, hleft]
  ring

variable {c : ℕ}

/-- Adding a multiple of `c` to the mode index does not change the J-set. -/
theorem jSet_add_mul {d : ℕ} (hd : 0 < d) (m z : ℤ) : jSet c d (m + c * z) = jSet c d m := by
  ext y
  rw [mem_jSet_iff hd, mem_jSet_iff hd]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + z, by ring_nf⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - z, by ring_nf⟩

/-- Translating a J-set by `u` adds `d u` to its mode index. -/
theorem image_add_jSet {d : ℕ} (hd : 0 < d) (m u : ℤ) :
    (jSet c d m).image ((u : ZMod c) + ·) = jSet c d (m + d * u) := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have key : ∀ k : ℤ, ((c : ℤ) * k + (m + d * u)) / d = ((c : ℤ) * k + m) / d + u := fun k => by
    rw [show (c : ℤ) * k + (m + d * u) = c * k + m + u * d by ring,
      Int.add_mul_ediv_right _ _ hd'.ne']
  ext y
  simp only [mem_image, mem_jSet_iff hd, exists_exists_eq_and]
  constructor <;> rintro ⟨k, rfl⟩ <;> exact ⟨k, by rw [key]; push_cast; ring⟩

/-- Two J-sets of the same cardinality are translates of each other. -/
theorem exists_jSet_eq_image_add {d : ℕ} (hd : 0 < d) (m m' : ℤ) :
    ∃ u : ℤ, jSet c d m' = (jSet c d m).image ((u : ZMod c) + ·) := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨t, u, h⟩ := exists_ediv_eq_ediv_add (c := (c : ℤ)) hd' m
  obtain ⟨t', u', h'⟩ := exists_ediv_eq_ediv_add (c := (c : ℤ)) hd' m'
  have key : ∀ k, ((c : ℤ) * k + m') / d = ((c : ℤ) * (k + t' - t) + m) / d + (u' - u) :=
    fun k => by rw [h', h, show k + t' - t + t = k + t' by ring]; ring
  refine ⟨u' - u, ?_⟩
  ext y
  simp only [mem_image, mem_jSet_iff hd, exists_exists_eq_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + t' - t, by rw [key]; push_cast; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - t' + t, by rw [key, show k - t' + t + t' - t = k by ring]; push_cast; ring⟩

variable [NeZero c]

/-- **Uniqueness up to rotation** (Clough–Douthett, Theorems 1.3 and 1.7; Demaine et al.,
Theorem 4.5). Two maximally even subsets of `ZMod c` of the same cardinality are rotations of
each other. -/
theorem exists_eq_image_add_of_isMaximallyEven {A B : Finset (ZMod c)}
    (hA : IsMaximallyEven A) (hB : IsMaximallyEven B) (hAB : A.card = B.card) :
    ∃ r : ZMod c, B = A.image (r + ·) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, ?_⟩
    rw [card_empty, eq_comm, card_eq_zero] at hAB
    simp [hAB]
  obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jSet A).1 hA
  obtain ⟨m', hm'⟩ := (isMaximallyEven_iff_exists_jSet B).1 hB
  obtain ⟨u, hu⟩ := exists_jSet_eq_image_add (c := c) hne.card_pos m m'
  refine ⟨u, ?_⟩
  rw [hm', ← hAB, hu, ← hm]

/-- The translates of a J-set are maximally even J-sets of the same cardinality. -/
theorem card_and_isMaximallyEven_image_add {d : ℕ} (hd : 0 < d) (hdc : d ≤ c) (m u : ℤ) :
    ((jSet c d m).image ((u : ZMod c) + ·)).card = d ∧
      IsMaximallyEven ((jSet c d m).image ((u : ZMod c) + ·)) := by
  rw [image_add_jSet hd]
  exact ⟨card_jSet hdc _, (isMaximallyEven_iff_exists_jSet _).2 ⟨_, by rw [card_jSet hdc]⟩⟩

omit [NeZero c] in
/-- The translation by a multiple of `c / gcd(c, d)` fixes a J-set. -/
theorem image_add_jSet_of_dvd {d : ℕ} (hd : 0 < d) (m q : ℤ) :
    (jSet c d m).image ((((c / Nat.gcd c d : ℕ) * q : ℤ) : ZMod c) + ·) = jSet c d m := by
  rw [image_add_jSet hd]
  have hdc : d * (c / Nat.gcd c d) = c * (d / Nat.gcd c d) := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left c d), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right c d),
      mul_comm]
  rw [show (d : ℤ) * ((c / Nat.gcd c d : ℕ) * q) = c * ((d / Nat.gcd c d : ℕ) * q) by
    rw [← mul_assoc, ← mul_assoc]; exact_mod_cast congrArg (· * q) (congrArg Nat.cast hdc),
    jSet_add_mul hd]

omit [NeZero c] in
/-- The sum of the elements of a translate `J + u` is `Σ J + |J| u`. -/
theorem sum_image_add (J : Finset (ZMod c)) (u : ZMod c) :
    ∑ y ∈ J.image (u + ·), y = J.card * u + ∑ y ∈ J, y := by
  rw [sum_image fun x _ y _ h => add_left_cancel h, sum_add_distrib, sum_const, nsmul_eq_mul]

/-- **The number of maximally even sets** (Clough–Douthett, Theorem 1.9; Amiot, Remark 3). For
`d ≤ c` there are exactly `c / gcd(c, d)` maximally even `d`-subsets of `ZMod c`. -/
theorem ncard_isMaximallyEven {d : ℕ} (hd : d ≤ c) :
    {A : Finset (ZMod c) | A.card = d ∧ IsMaximallyEven A}.ncard = c / Nat.gcd c d := by
  have hc := Nat.pos_of_ne_zero (NeZero.ne c)
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · have : {A : Finset (ZMod c) | A.card = 0 ∧ IsMaximallyEven A} = {∅} := by
      ext A
      simp only [Set.mem_ofPred_eq, card_eq_zero, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ isMaximallyEven_empty⟩⟩
    rw [this, Set.ncard_singleton, Nat.gcd_zero_right, Nat.div_self hc]
  have hJme : IsMaximallyEven (jSet c d 0) :=
    (isMaximallyEven_iff_exists_jSet _).2 ⟨0, by rw [card_jSet hd]⟩
  have hset : {A : Finset (ZMod c) | A.card = d ∧ IsMaximallyEven A} =
      ((range (c / Nat.gcd c d)).image
        fun u : ℕ => (jSet c d 0).image (((u : ℤ) : ZMod c) + ·) : Set (Finset (ZMod c))) := by
    ext B
    simp only [Set.mem_ofPred_eq, coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hBc, hB⟩
      obtain ⟨r, rfl⟩ := exists_eq_image_add_of_isMaximallyEven hJme hB
        (by rw [hBc, card_jSet hd])
      refine ⟨r.val % (c / Nat.gcd c d), Nat.mod_lt _ (Nat.div_pos (Nat.gcd_le_left d hc)
        (Nat.gcd_pos_of_pos_left d hc)), ?_⟩
      conv_lhs => rw [← image_add_jSet_of_dvd hd0 0 (r.val / (c / Nat.gcd c d) : ℕ)]
      rw [image_image]
      refine image_congr fun x _ => ?_
      simp only [Function.comp_apply]
      rw [← add_assoc]
      congr 1
      conv_rhs => rw [← ZMod.natCast_zmod_val r, ← Nat.mod_add_div r.val (c / Nat.gcd c d)]
      simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
    · rintro ⟨u, -, rfl⟩
      exact card_and_isMaximallyEven_image_add hd0 hd 0 u
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn, card_range]
  intro u hu v hv huv
  simp only [coe_range, Set.mem_Iio] at hu hv
  have hs := congrArg (fun s => ∑ y ∈ s, y) huv
  simp only [sum_image_add, card_jSet hd, add_left_inj] at hs
  have h : ((d * u : ℕ) : ZMod c) = ((d * v : ℕ) : ZMod c) := by push_cast at hs ⊢; exact hs
  exact Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.cancel_left_div_gcd hc ((ZMod.natCast_eq_natCast_iff _ _ _).1 h)) hu hv

end TauCeti.MaximallyEven
