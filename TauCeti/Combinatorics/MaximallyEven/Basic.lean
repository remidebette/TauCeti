/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Qify

/-!
# Maximally even sets: definitions and the J-representation

A subset `A` of `ZMod c` of cardinality `d` is listed from its smallest residue upwards and
continued periodically, `noteSeq A (i + d) = noteSeq A i + c`. Following Clough and Douthett, `A`
is *maximally even* when, for every `ℓ`, the difference `noteSeq A (i + ℓ) - noteSeq A i` is
`⌊ℓ c / d⌋` or `⌈ℓ c / d⌉` for every `i`. Read in music, `ZMod 12` is the chromatic circle, `ℓ`
a generic interval and the difference its size in semitones; the diatonic and pentatonic scales
are the maximally even sets of sizes `7` and `5`.

## Main definitions

* `TauCeti.MaximallyEven.noteSeq`: the elements of `A`, listed upwards and continued
  periodically.
* `TauCeti.MaximallyEven.stepWord`: the differences of consecutive terms of `noteSeq A`.
* `TauCeti.MaximallyEven.IsMaximallyEven`: Clough–Douthett maximal evenness.
* `TauCeti.MaximallyEven.jSet`: the set `{⌊(c k + m) / d⌋ mod c : 0 ≤ k < d}`.

## Main results

* `TauCeti.MaximallyEven.noteSeq_eq_of_strictMono`: a strictly increasing `a : ℤ → ℤ` whose
  values are exactly the integers with residue in a nonempty `A` enumerates `A` in the order of
  `noteSeq A`, `noteSeq A i = a (s + i)` for some `s`. This bridges scales read upward on `ℤ`
  and subsets of `ZMod c`.
* `TauCeti.MaximallyEven.isMaximallyEven_iff_abs_lt`: for nonempty `A`, maximal evenness says
  that the defect `|A| · noteSeq A i - c i` never moves by `|A|` or more.
* `TauCeti.MaximallyEven.IsMaximallyEven.exists_noteSeq_eq`: a nonempty maximally even set has
  `noteSeq A i = ⌊(c i + M) / |A|⌋` for some integer `M`.
* `TauCeti.MaximallyEven.isMaximallyEven_iff_exists_jSet`: **the J-representation**
  (Clough–Douthett): `A` is maximally even if and only if `A = jSet c |A| m` for some `m`.

The proof of the J-representation goes through the defect: the sequence `⌊(c i + m) / d⌋` is the
one whose defect stays in the window `(m - d, m]`, and maximal evenness bounds the swing of the
defect by `d`.

## References

* J. Clough, J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173:
  Definition 1.7 (p. 96), Definition 1.8 (p. 100), Theorem 1.2 (p. 102), Theorem 1.5 (p. 108).
* E. D. Demaine, F. Gomez-Martin, H. Meijer, D. Rappaport, P. Taslakian, G. T. Toussaint,
  T. Winograd, D. R. Wood, *The distance geometry of music*, Comput. Geom. 42 (2009) 429–454,
  arXiv:0705.4085: Theorem 4.1, properties (⋆) and (⋆⋆).
* E. Amiot, *Gammes bien réparties et transformée de Fourier discrète*, arXiv:math/0604210
  (2006): Theorems 9 and 10, Remark 2.
-/

@[expose] public section

namespace TauCeti.MaximallyEven

open Finset

variable {c : ℕ}

/-- The elements of `A ⊆ ZMod c`, listed from the smallest residue upwards and continued
periodically: for `i = q |A| + r` with `r < |A|`, the `r`-th smallest residue of `A` (as an
integer in `[0, c)`) plus `q c`. It is `0` for the empty set. -/
def noteSeq (A : Finset (ZMod c)) (i : ℕ) : ℤ :=
  (((A.image ZMod.val).sort (· ≤ ·)).getD (i % A.card) 0 : ℤ) + ((i / A.card : ℕ) : ℤ) * c

/-- The step word of `A`: the differences of consecutive elements of `noteSeq A`. -/
def stepWord (A : Finset (ZMod c)) (i : ℕ) : ℤ :=
  noteSeq A (i + 1) - noteSeq A i

/-- Clough–Douthett maximal evenness: for every position `i` and every generic span `ℓ`, the
specific span `noteSeq A (i + ℓ) - noteSeq A i` is `⌊ℓ c / |A|⌋` or `⌈ℓ c / |A|⌉`. -/
def IsMaximallyEven (A : Finset (ZMod c)) : Prop :=
  ∀ i ℓ : ℕ,
    noteSeq A (i + ℓ) - noteSeq A i = ⌊((ℓ * c : ℕ) : ℚ) / A.card⌋ ∨
      noteSeq A (i + ℓ) - noteSeq A i = ⌈((ℓ * c : ℕ) : ℚ) / A.card⌉

/-- The Clough–Douthett set `J(c, d, m) = {⌊(c k + m) / d⌋ : 0 ≤ k < d}`, reduced mod `c`. -/
def jSet (c d : ℕ) (m : ℤ) : Finset (ZMod c) :=
  (range d).image fun k : ℕ => ((⌊(((c * k : ℕ) : ℤ) + m : ℚ) / d⌋ : ℤ) : ZMod c)

/-! ### Integer floors -/

/-- The two bounds of `⌊(c k + m) / d⌋`: the defect `d ⌊(c k + m) / d⌋ - c k` lies in the window
`(m - d, m]`. -/
private theorem defect_ediv_mem (c m k : ℤ) {d : ℤ} (hd : 0 < d) :
    m - d < d * ((c * k + m) / d) - c * k ∧ d * ((c * k + m) / d) - c * k ≤ m := by
  have e := Int.emod_add_mul_ediv (c * k + m) d
  have r0 := Int.emod_nonneg (c * k + m) hd.ne'
  have r1 := Int.emod_lt_of_pos (c * k + m) hd
  constructor <;> linarith

/-- An integer `x` is `⌊n / d⌋` or `⌈n / d⌉` exactly when `|d x - n| < d`. -/
private theorem eq_floor_or_eq_ceil_iff {x n : ℤ} {d : ℕ} (hd : 0 < d) :
    (x = ⌊(n : ℚ) / d⌋ ∨ x = ⌈(n : ℚ) / d⌉) ↔ |(d : ℤ) * x - n| < d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [eq_comm, Int.floor_eq_iff, eq_comm (a := x), Int.ceil_eq_iff, le_div_iff₀ hd',
    div_lt_iff₀ hd', lt_div_iff₀ hd', div_le_iff₀ hd', abs_lt]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> qify <;> linarith
  · rintro ⟨h1, h2⟩
    qify at h1 h2
    rcases le_or_gt ((d : ℚ) * x) n with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-! ### The J-set -/

/-- The J-set with the floor written as integer division. -/
theorem jSet_eq (c d : ℕ) (m : ℤ) :
    jSet c d m = (range d).image fun k : ℕ => ((((c : ℤ) * k + m) / d : ℤ) : ZMod c) := by
  unfold jSet
  congr 1
  funext k
  rw [← Int.cast_natCast, ← Int.cast_add, Rat.floor_intCast_div_natCast]
  push_cast
  rfl

/-- The sequence `k ↦ ⌊(c k + m) / d⌋` goes up by `c` every `d` steps. -/
private theorem ediv_add_mul (c m k z : ℤ) {d : ℤ} (hd : 0 < d) :
    (c * (k + d * z) + m) / d = (c * k + m) / d + c * z := by
  rw [show c * (k + d * z) + m = c * k + m + c * z * d by ring,
    Int.add_mul_ediv_right _ _ hd.ne']

/-- The elements of `jSet c d m` are the residues of `⌊(c k + m) / d⌋` for all integers `k`. -/
theorem mem_jSet_iff {d : ℕ} (hd : 0 < d) {m : ℤ} {y : ZMod c} :
    y ∈ jSet c d m ↔ ∃ k : ℤ, ((((c : ℤ) * k + m) / d : ℤ) : ZMod c) = y := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  rw [jSet_eq, mem_image]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(k % d).toNat, mem_range.2 ?_, ?_⟩
    · have := Int.emod_lt_of_pos k hd'
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg k hd'.ne')]
      conv_rhs => rw [← Int.emod_add_mul_ediv k d, ediv_add_mul _ _ _ _ hd']
      push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero]

/-- The integers with residue in `jSet c d m` are the values of `⌊(c k + m) / d⌋`. -/
theorem intCast_mem_jSet_iff {d : ℕ} (hd : 0 < d) {m : ℤ} {x : ℤ} :
    (x : ZMod c) ∈ jSet c d m ↔ ∃ k : ℤ, ((c : ℤ) * k + m) / d = x := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  rw [mem_jSet_iff hd]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hk
    exact ⟨k + d * z, by rw [ediv_add_mul _ _ _ _ hd']; linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- For `0 < d ≤ c` the sequence `⌊(c k + m) / d⌋` is strictly increasing. -/
private theorem strictMono_ediv {c d : ℤ} (hd : 0 < d) (hdc : d ≤ c) (m : ℤ) :
    StrictMono fun k : ℤ => (c * k + m) / d := by
  refine strictMono_int_of_lt_succ fun k => ?_
  obtain ⟨-, h2⟩ := defect_ediv_mem c m k hd
  obtain ⟨h3, -⟩ := defect_ediv_mem c m (k + 1) hd
  by_contra h
  have := mul_le_mul_of_nonneg_left (not_lt.1 h) hd.le
  linarith

variable [NeZero c]

omit [NeZero c] in
/-- For `d ≤ c` the J-set has `d` elements. -/
theorem card_jSet {d : ℕ} (hdc : d ≤ c) (m : ℤ) : (jSet c d m).card = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [jSet]
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hs := strictMono_ediv (c := c) hd' (by exact_mod_cast hdc) m
  rw [jSet_eq, card_image_of_injOn, card_range]
  intro k hk l hl hkl
  simp only [coe_range, Set.mem_Iio] at hk hl
  simp only at hkl
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hkl
  have hb : ∀ j : ℕ, j < d → ((c : ℤ) * 0 + m) / d ≤ ((c : ℤ) * j + m) / d ∧
      ((c : ℤ) * j + m) / d < ((c : ℤ) * 0 + m) / d + c := by
    intro j hj
    refine ⟨hs.monotone (by positivity), ?_⟩
    have := hs (show (j : ℤ) < 0 + d * 1 by omega)
    simp only at this
    rwa [ediv_add_mul _ _ _ _ hd', mul_one] at this
  have h0 : ((c : ℤ) * l + m) / d - ((c : ℤ) * k + m) / d = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd ⟨z, hz⟩ (abs_lt.2 ⟨?_, ?_⟩) <;>
      linarith [hb k hk, hb l hl]
  exact_mod_cast (hs.injective (by linarith : ((c : ℤ) * k + m) / d = ((c : ℤ) * l + m) / d))

/-! ### The note sequence -/

/-- The sorted list of the residues of `A` has length `|A|`. -/
theorem length_sort_image_val (A : Finset (ZMod c)) :
    ((A.image ZMod.val).sort (· ≤ ·)).length = A.card := by
  rw [length_sort, card_image_of_injective _ (ZMod.val_injective c)]

omit [NeZero c] in
/-- `noteSeq A (r + q |A|)` is the `r`-th smallest residue plus `q c`. -/
theorem noteSeq_add_mul {A : Finset (ZMod c)} {r : ℕ} (hr : r < A.card) (q : ℕ) :
    noteSeq A (r + q * A.card) =
      (((A.image ZMod.val).sort (· ≤ ·)).getD r 0 : ℤ) + q * c := by
  have hd : 0 < A.card := by omega
  unfold noteSeq
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.add_mul_div_right _ _ hd,
    Nat.div_eq_of_lt hr, zero_add]

/-- Each sorted residue of `A` lies below `c`, and its residue lies in `A`. -/
theorem getD_sort_mem {A : Finset (ZMod c)} {r : ℕ} (hr : r < A.card) :
    ((A.image ZMod.val).sort (· ≤ ·)).getD r 0 < c ∧
      ((((A.image ZMod.val).sort (· ≤ ·)).getD r 0 : ℕ) : ZMod c) ∈ A := by
  rw [List.getD_eq_getElem _ _ (by rw [length_sort_image_val]; exact hr)]
  obtain ⟨a, ha, he⟩ := mem_image.1 ((mem_sort _).1 (List.getElem_mem
    (l := (A.image ZMod.val).sort (· ≤ ·)) (by rw [length_sort_image_val]; exact hr)))
  rw [← he, ZMod.natCast_zmod_val]
  exact ⟨ZMod.val_lt a, ha⟩

/-- The sorted residues of `A` increase strictly. -/
theorem getD_sort_lt {A : Finset (ZMod c)} {r : ℕ} (hr : r + 1 < A.card) :
    ((A.image ZMod.val).sort (· ≤ ·)).getD r 0 <
      ((A.image ZMod.val).sort (· ≤ ·)).getD (r + 1) 0 := by
  have hl := length_sort_image_val A
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact List.pairwise_iff_getElem.1 (sortedLT_sort _).pairwise r (r + 1) (by omega) (by omega)
    (by omega)

omit [NeZero c] in
/-- `noteSeq A` goes up by `c` every `|A|` steps. -/
theorem noteSeq_add_card {A : Finset (ZMod c)} (hA : A.Nonempty) (i : ℕ) :
    noteSeq A (i + A.card) = noteSeq A i + c := by
  have hd := hA.card_pos
  unfold noteSeq
  rw [Nat.add_mod_right, Nat.add_div_right _ hd]
  push_cast
  ring

omit [NeZero c] in
/-- The decomposition `i = i % |A| + (i / |A|) |A|`. -/
theorem noteSeq_eq (A : Finset (ZMod c)) (i : ℕ) :
    noteSeq A i = (((A.image ZMod.val).sort (· ≤ ·)).getD (i % A.card) 0 : ℤ) +
      (i / A.card : ℕ) * c := rfl

/-- The values of `noteSeq A` are nonnegative, with residue in `A`. -/
theorem noteSeq_nonneg_and_mem {A : Finset (ZMod c)} (hA : A.Nonempty) (i : ℕ) :
    0 ≤ noteSeq A i ∧ ((noteSeq A i : ℤ) : ZMod c) ∈ A := by
  have hr := Nat.mod_lt i hA.card_pos
  rw [noteSeq_eq A]
  refine ⟨by positivity, ?_⟩
  push_cast
  rw [ZMod.natCast_self, mul_zero, add_zero]
  exact (getD_sort_mem hr).2

/-- A nonempty set has a strictly increasing note sequence. -/
theorem strictMono_noteSeq {A : Finset (ZMod c)} (hA : A.Nonempty) : StrictMono (noteSeq A) := by
  have hd := hA.card_pos
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hi : i = i % A.card + i / A.card * A.card := (Nat.mod_add_div' i A.card).symm
  have hr := Nat.mod_lt i hd
  rcases lt_or_eq_of_le (show i % A.card + 1 ≤ A.card by omega) with h | h
  · rw [hi, show i % A.card + i / A.card * A.card + 1 = (i % A.card + 1) + i / A.card * A.card by
      ring, noteSeq_add_mul hr, noteSeq_add_mul h]
    have := getD_sort_lt h
    push_cast
    omega
  · have e : i % A.card + i / A.card * A.card + 1 = 0 + (i / A.card + 1) * A.card := by
      rw [add_mul, one_mul]; linarith
    rw [hi, e, noteSeq_add_mul hr, noteSeq_add_mul hd]
    have h1 : (((A.image ZMod.val).sort (· ≤ ·)).getD (i % A.card) 0 : ℤ) < c := by
      exact_mod_cast (getD_sort_mem hr).1
    push_cast
    linarith

/-- Every nonnegative integer with residue in `A` is a value of `noteSeq A`. -/
theorem exists_noteSeq_eq_of_mem {A : Finset (ZMod c)} {x : ℤ} (hx : 0 ≤ x)
    (hxA : (x : ZMod c) ∈ A) : ∃ i, noteSeq A i = x := by
  have hc : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hmem : (x : ZMod c).val ∈ (A.image ZMod.val).sort (· ≤ ·) :=
    (mem_sort _).2 (mem_image_of_mem _ hxA)
  obtain ⟨r, hr, he⟩ := List.getElem_of_mem hmem
  rw [length_sort_image_val] at hr
  refine ⟨r + (x / c).toNat * A.card, ?_⟩
  rw [noteSeq_add_mul hr, List.getD_eq_getElem _ _ (by rw [length_sort_image_val]; exact hr), he,
    ZMod.val_intCast, Int.toNat_of_nonneg (Int.ediv_nonneg hx hc.le)]
  have := Int.emod_add_mul_ediv x c
  linarith

/-- **The bridge.** A strictly increasing `a : ℤ → ℤ` whose values are exactly the integers with
residue in a nonempty `A` is `noteSeq A`, read from some index `s`. -/
theorem noteSeq_eq_of_strictMono {A : Finset (ZMod c)} (hA : A.Nonempty) {a : ℤ → ℤ}
    (ha : StrictMono a) (hS : ∀ x : ℤ, (x : ZMod c) ∈ A ↔ ∃ k, a k = x) :
    ∃ s : ℤ, ∀ i : ℕ, noteSeq A i = a (s + i) := by
  have hN := strictMono_noteSeq hA
  obtain ⟨s, hs⟩ := (hS _).1 (noteSeq_nonneg_and_mem hA 0).2
  refine ⟨s, fun i => ?_⟩
  induction i with
  | zero => simpa using hs.symm
  | succ i ih =>
    obtain ⟨j, hj⟩ := (hS _).1 (noteSeq_nonneg_and_mem hA (i + 1)).2
    have hj1 : s + i < j := ha.lt_iff_lt.1 (by rw [hj, ← ih]; exact hN (Nat.lt_succ_self i))
    obtain ⟨k, hk⟩ := exists_noteSeq_eq_of_mem
      (show 0 ≤ a (s + (i + 1 : ℕ)) by
        have := ha (show s + i < s + (i + 1 : ℕ) by push_cast; omega)
        have := (noteSeq_nonneg_and_mem hA i).1
        omega)
      ((hS _).2 ⟨_, rfl⟩)
    have hk1 : i < k := hN.lt_iff_lt.1 (by
      rw [hk, ih]; exact ha (show s + i < s + (i + 1 : ℕ) by push_cast; omega))
    have h1 : noteSeq A (i + 1) ≤ noteSeq A k := hN.monotone hk1
    have h2 : a (s + (i + 1 : ℕ)) ≤ a j := ha.monotone (by push_cast; omega)
    rw [hj] at h2
    omega

/-! ### Maximal evenness through the defect -/

omit [NeZero c] in
/-- The empty set is maximally even. -/
theorem isMaximallyEven_empty : IsMaximallyEven (∅ : Finset (ZMod c)) := by
  intro i ℓ
  left
  simp [noteSeq]

omit [NeZero c] in
/-- For nonempty `A`, maximal evenness says `| |A| (noteSeq A (i + ℓ) - noteSeq A i) - ℓ c | < |A|`
for all `i` and `ℓ`. -/
theorem isMaximallyEven_iff_abs_lt {A : Finset (ZMod c)} (hA : A.Nonempty) :
    IsMaximallyEven A ↔
      ∀ i ℓ : ℕ, |(A.card : ℤ) * (noteSeq A (i + ℓ) - noteSeq A i) - ℓ * c| < A.card := by
  refine forall_congr' fun i => forall_congr' fun ℓ => ?_
  have h := eq_floor_or_eq_ceil_iff (x := noteSeq A (i + ℓ) - noteSeq A i)
    (n := ((ℓ * c : ℕ) : ℤ)) hA.card_pos
  rw [Int.cast_natCast] at h
  rw [h]
  push_cast
  rfl

omit [NeZero c] in
/-- In a nonempty maximally even set the defect `|A| noteSeq A i - c i` swings by less than
`|A|`. -/
theorem IsMaximallyEven.abs_defect_sub_lt {A : Finset (ZMod c)} (hme : IsMaximallyEven A)
    (hA : A.Nonempty) (i j : ℕ) :
    |((A.card : ℤ) * noteSeq A j - c * j) - ((A.card : ℤ) * noteSeq A i - c * i)| < A.card := by
  have h := (isMaximallyEven_iff_abs_lt hA).1 hme
  rcases le_total i j with hij | hij
  · obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hij
    have := h i ℓ
    push_cast
    convert this using 2
    ring
  · obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hij
    have := h j ℓ
    rw [abs_sub_comm]
    push_cast
    convert this using 2
    ring

omit [NeZero c] in
/-- A nonempty maximally even set is `noteSeq A i = ⌊(c i + M) / |A|⌋` for an integer `M` (the
maximum of the defect). -/
theorem IsMaximallyEven.exists_noteSeq_eq {A : Finset (ZMod c)} (hme : IsMaximallyEven A)
    (hA : A.Nonempty) : ∃ M : ℤ, ∀ i : ℕ, noteSeq A i = ((c : ℤ) * i + M) / A.card := by
  have hd := hA.card_pos
  have hd' : (0 : ℤ) < A.card := by exact_mod_cast hd
  set e : ℕ → ℤ := fun i => (A.card : ℤ) * noteSeq A i - c * i with he
  have hper : ∀ q r, e (r + q * A.card) = e r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← ih, show r + (q + 1) * A.card = (r + q * A.card) + A.card by ring]
      simp only [he, noteSeq_add_card hA]
      push_cast
      ring
  obtain ⟨i₀, -, hi₀⟩ := exists_max_image (range A.card) e (nonempty_range_iff.2 hd.ne')
  refine ⟨e i₀, fun i => ?_⟩
  have hle : e i ≤ e i₀ := by
    rw [← Nat.mod_add_div' i A.card, hper]
    exact hi₀ _ (mem_range.2 (Nat.mod_lt i hd))
  have hlt := (abs_lt.1 (hme.abs_defect_sub_lt hA i i₀)).2
  simp only [he] at hle hlt ⊢
  exact ((Int.ediv_eq_iff_of_pos hd').2 ⟨by linarith, by linarith⟩).symm

/-- The residues of `noteSeq A` over one period are the elements of `A`. -/
theorem image_noteSeq (A : Finset (ZMod c)) :
    (range A.card).image (fun i => ((noteSeq A i : ℤ) : ZMod c)) = A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    exact (noteSeq_nonneg_and_mem hA i).2
  · obtain ⟨i, hi⟩ := exists_noteSeq_eq_of_mem (A := A) (x := (y.val : ℤ)) (by positivity)
      (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact hy)
    refine mem_image.2 ⟨i % A.card, mem_range.2 (Nat.mod_lt i hA.card_pos), ?_⟩
    have h1 := noteSeq_eq A i
    have h2 := noteSeq_eq A (i % A.card)
    rw [Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt i hA.card_pos)] at h2
    rw [h2, ← sub_eq_iff_eq_add.2 h1, hi]
    push_cast
    rw [ZMod.natCast_self, mul_zero, sub_zero, ZMod.natCast_zmod_val]
    ring

omit [NeZero c] in
/-- The empty set is the only set of cardinality `0`, and it is `jSet c 0 m`. -/
theorem jSet_zero (m : ℤ) : jSet c 0 m = ∅ := by
  simp [jSet]

/-- **The J-representation** (Clough–Douthett, Theorems 1.2 and 1.5; Demaine et al.,
Theorem 4.1, (⋆) ⇔ (B); Amiot, Theorems 9 and 10). A subset of `ZMod c` is maximally even if and
only if it is a set `J(c, |A|, m)` for some integer `m`. -/
theorem isMaximallyEven_iff_exists_jSet (A : Finset (ZMod c)) :
    IsMaximallyEven A ↔ ∃ m : ℤ, A = jSet c A.card m := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [card_empty, jSet_zero, exists_const, iff_true]
    exact isMaximallyEven_empty
  have hd := hA.card_pos
  have hd' : (0 : ℤ) < A.card := by exact_mod_cast hd
  constructor
  · intro hme
    obtain ⟨M, hM⟩ := hme.exists_noteSeq_eq hA
    refine ⟨M, ?_⟩
    conv_lhs => rw [← image_noteSeq A]
    rw [jSet_eq]
    exact image_congr fun i _ => by rw [hM]
  · rintro ⟨m, hm⟩
    have hdc : A.card ≤ c := by
      simpa using card_le_univ A
    obtain ⟨s, hs⟩ := noteSeq_eq_of_strictMono hA
      (strictMono_ediv (c := (c : ℤ)) hd' (by exact_mod_cast hdc) m)
      (fun x => by nth_rewrite 1 [hm]; exact intCast_mem_jSet_iff hd)
    rw [isMaximallyEven_iff_abs_lt hA]
    intro i ℓ
    rw [hs, hs]
    obtain ⟨h1, h2⟩ := defect_ediv_mem c m (s + i) hd'
    obtain ⟨h3, h4⟩ := defect_ediv_mem c m (s + (i + ℓ : ℕ)) hd'
    rw [abs_lt]
    push_cast at h3 h4 ⊢
    constructor <;> nlinarith

end TauCeti.MaximallyEven
