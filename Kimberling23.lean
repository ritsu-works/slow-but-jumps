import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Ring

/-!
# Clark Kimberling's Problem 23 and a growth theorem

Problem source: https://faculty.evansville.edu/ck6/integer/unsolved.html
Related prior solution: https://github.com/z0lw/kimberling-23
See README.md for scope, references, and the distinction between the original
classification and the additional growth result.

Main declarations in the Kimberling namespace:
* characterization, monic_characterization — closed rational interval tests
* slow_growth — geometric windows with room allow long arithmetic blocks
* countable_ratio_cap, beatty_hole — restrictions on adjacent quotients
* slow_but_jumps — uncountably many slopes in (3,4) exhibit the contrast
-/

/- Section Stabilize -/

/-!
Finite Hankel dependence and rigidity for Kimberling's Problem 23.

A nonzero vector annihilating the first N windows need not end in a
nonzero coordinate. We use its last *nonzero* coordinate. All arithmetic
on window positions is over the natural numbers, with the endpoint N
excluded. No boundedness or consistency of the chosen coefficients is
assumed.
-/

namespace Kimberling

/-- A dependence of the d+1 columns of the first N Hankel windows. -/
def Dep (u : ℕ → ℤ) (d N : ℕ) : Prop :=
  ∃ c : Fin (d+1) → ℝ, c ≠ 0 ∧
    ∀ j : ℕ, j < N → ∑ i : Fin (d+1), c i * (u (j + i.val) : ℝ) = 0

/-- A nonzero polynomial in the forward shift annihilates the sequence. -/
def Recurrent (u : ℕ → ℤ) : Prop :=
  ∃ d : ℕ, ∃ c : Fin (d+1) → ℝ, c ≠ 0 ∧
    ∀ j : ℕ, ∑ i : Fin (d+1), c i * (u (j + i.val) : ℝ) = 0

variable {d : ℕ}

/-- Apply a polynomial in the forward shift. -/
private def shiftSum (c : Fin (d+1) → ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i, c i * f (j + i.val)

private theorem top_index {c : Fin (d+1) → ℝ} (hc : c ≠ 0) :
    ∃ m : Fin (d+1), c m ≠ 0 ∧ ∀ i, c i ≠ 0 → i.val ≤ m.val := by
  classical
  let s := Finset.univ.filter fun i => c i ≠ 0
  have mem (i) : i ∈ s ↔ c i ≠ 0 := by simp [s]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  obtain ⟨m, hm, h⟩ := Finset.exists_max_image s Fin.val ⟨i, (mem i).mpr hi⟩
  exact ⟨m, (mem m).mp hm, fun a ha => h a ((mem a).mpr ha)⟩

private theorem shift_comm (a b : Fin (d+1) → ℝ) (f : ℕ → ℝ) (j : ℕ) :
    shiftSum a (shiftSum b f) j = shiftSum b (shiftSum a f) j := by
  simp only [shiftSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [Nat.add_right_comm j k.val i.val, mul_left_comm]

/-- Forward propagation using only the support of a nonzero polynomial. -/
private theorem propagate {c : Fin (d+1) → ℝ} {m : Fin (d+1)}
    (hm : c m ≠ 0) (ht : ∀ i, c i ≠ 0 → i.val ≤ m.val)
    {f : ℕ → ℝ} {N : ℕ} (hfirst : ∀ i < d, i < N → f i = 0)
    (hstep : ∀ j, j + m.val < N → shiftSum c f j = 0) :
    ∀ i < N, f i = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hnd : n < d
    · exact hfirst n hnd hn
    let j := n - m.val
    have hj : j + m.val = n := by dsimp [j]; omega
    have eq := hstep j (by omega)
    unfold shiftSum at eq
    rw [Finset.sum_eq_single m, hj] at eq
    · exact (mul_eq_zero.mp eq).resolve_left hm
    · intro i _ hi
      by_cases hci : c i = 0
      · rw [hci, zero_mul]
      have hle := ht i hci
      have hne : i.val ≠ m.val := fun e => hi (Fin.ext e)
      exact mul_eq_zero_of_right _ (ih (j + i.val) (by omega) (by omega))
    · simp

/-- If a short relation holds at the beginning, a long dependence extends
it, up to exactly the boundary needed for propagation. -/
private theorem extend_relation {u : ℕ → ℤ} {N : ℕ} (hu : Dep u d N)
    {b : Fin (d+1) → ℝ} {m : Fin (d+1)}
    (ht : ∀ i, b i ≠ 0 → i.val ≤ m.val)
    (hfirst : ∀ j < d, j < N → shiftSum b (fun t => (u t : ℝ)) j = 0) :
    ∀ j, j + m.val < N → shiftSum b (fun t => (u t : ℝ)) j = 0 := by
  obtain ⟨a, ha, hea⟩ := hu
  obtain ⟨k, hk, htop⟩ := top_index ha
  have hstep : ∀ j, j + k.val < N - m.val →
      shiftSum a (shiftSum b (fun t => (u t : ℝ))) j = 0 := by
    intro j hj
    rw [shift_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : b i = 0
    · rw [hi, zero_mul]
    have hle := ht i hi
    exact mul_eq_zero_of_right _ (hea (j + i.val) (by omega))
  intro j hj
  exact propagate hk htop (fun t h hd => hfirst t h (by omega)) hstep j (by omega)

/-- Two finite words with the same first 2d entries agree up to N if
their Hankel windows separately have order-at-most-d relations. -/
theorem stabilize {u v : ℕ → ℤ} {d N : ℕ} (hu : Dep u d N) (hv : Dep v d N)
    (h : ∀ i < 2*d, u i = v i) : ∀ i < N, u i = v i := by
  obtain ⟨b, hb, heb⟩ := hv
  obtain ⟨m, hm, ht⟩ := top_index hb
  have first : ∀ j < d, j < N → shiftSum b (fun t => (u t : ℝ)) j = 0 := by
    intro j hj hjN
    refine Eq.trans ?_ (heb j hjN)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [h (j + i.val) (by omega)]
  have hu' := extend_relation hu ht first
  let f := fun t => (u t : ℝ) - (v t : ℝ)
  have hzero : ∀ i < d, i < N → f i = 0 := by
    intro i hi _
    exact sub_eq_zero.mpr (congrArg Int.cast (h i (by omega)))
  have hstep : ∀ j, j + m.val < N → shiftSum b f j = 0 := by
    intro j hj
    simp only [shiftSum, f, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((hu' j hj).trans (heb j (by omega)).symm)
  intro i hi
  exact Int.cast_inj.mp (sub_eq_zero.mp (propagate hm ht hzero hstep i hi))

/-- A single dependence on the initial d windows suffices as soon as
every finite number of windows separately has a dependence. -/
theorem recurrent_of_dep {u : ℕ → ℤ} {d : ℕ} (hu : ∀ N, Dep u d N) : Recurrent u := by
  obtain ⟨b, hb, heb⟩ := hu d
  obtain ⟨m, _, ht⟩ := top_index hb
  refine ⟨d, b, hb, fun j => ?_⟩
  exact extend_relation (hu (j + m.val + 1)) ht (fun t h _ => heb t h) j (by omega)

end Kimberling

namespace Kimberling

/-- With a uniform finite-window rank bound, every dependence on the first
d windows annihilates the entire sequence. -/
theorem annihilator_of_dep {u : ℕ → ℤ} {d : ℕ} (hu : ∀ N, Dep u d N)
    {b : Fin (d+1) → ℝ} (hb : b ≠ 0)
    (h : ∀ j : ℕ, j < d → ∑ i : Fin (d+1), b i * (u (j + i.val) : ℝ) = 0) :
    ∀ j : ℕ, ∑ i : Fin (d+1), b i * (u (j + i.val) : ℝ) = 0 := by
  obtain ⟨m, _, ht⟩ := top_index hb
  intro j
  exact extend_relation (hu (j + m.val + 1)) ht (fun t ht' _ => h t ht') j (by omega)

end Kimberling

/- Section Growth -/

namespace Kimberling

/-- A sequence satisfying a nontrivial real constant-coefficient recurrence has
an exponential bound. The last nonzero coefficient need not be the last slot. -/
theorem exp_growth {u : ℕ → ℤ} {d : ℕ} {c : Fin (d+1) → ℝ} (hc : c ≠ 0)
    (h : ∀ j : ℕ, ∑ i : Fin (d+1), c i * (u (j + i.val) : ℝ) = 0) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ j, |(u j : ℝ)| ≤ (B : ℝ)^(j+1) := by
  classical
  let S := Finset.univ.filter (fun i : Fin (d+1) => c i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m := S.max' hS
  have hm : c m ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hpos := abs_pos.mpr hm
  let T := Finset.univ.erase m
  let A : ℝ := ∑ i ∈ Finset.range m.val, |(u i : ℝ)|
  let C : ℝ := ∑ i ∈ T, |c i|
  obtain ⟨B, hB⟩ := exists_nat_gt (max (2 : ℝ) (max A (C / |c m|)))
  obtain ⟨h2, hAC⟩ := max_le_iff.mp hB.le
  obtain ⟨hA, hC⟩ := max_le_iff.mp hAC
  have h1 : 1 ≤ (B : ℝ) := le_trans (by norm_num) h2
  have hCB : C ≤ (B : ℝ) * |c m| := (div_le_iff₀ hpos).mp hC
  refine ⟨B, by exact_mod_cast h2, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m.val
    · calc
        |(u n : ℝ)| ≤ A := Finset.single_le_sum (f := fun i => |(u i : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn)
        _ ≤ (B : ℝ) := hA
        _ ≤ (B : ℝ)^(n+1) := by
          simpa only [pow_one] using
            (pow_le_pow_right₀ h1 (show 1 ≤ n+1 by omega))
    let j := n - m.val
    have hj : j + m.val = n := Nat.sub_add_cancel (Nat.le_of_not_gt hn)
    let f := fun i : Fin (d+1) => c i * (u (j + i.val) : ℝ)
    have he : c m * (u n : ℝ) = -∑ i ∈ T, f i := by
      have hz : ∑ i ∈ T, f i + f m = 0 :=
        (Finset.sum_erase_add Finset.univ f (Finset.mem_univ m)).trans (h j)
      have heq := eq_neg_of_add_eq_zero_right hz
      simpa only [f, hj] using heq
    apply le_of_mul_le_mul_left _ hpos
    calc
      |c m| * |(u n : ℝ)| = |∑ i ∈ T, f i| := by rw [← abs_mul, he, abs_neg]
      _ ≤ ∑ i ∈ T, |f i| := Finset.abs_sum_le_sum_abs f T
      _ ≤ ∑ i ∈ T, |c i| * (B : ℝ)^n := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hci : c i = 0
        · simp [f, hci]
        have him : i ≤ m :=
          Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
        have hlt : i.val < m.val :=
          Fin.lt_def.mp (lt_of_le_of_ne him (Finset.mem_erase.mp hi).1)
        have hk : j + i.val < n := by omega
        dsimp only [f]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((ih _ hk).trans (pow_le_pow_right₀ h1 (by omega))) (abs_nonneg _)
      _ = C * (B : ℝ)^n := (Finset.sum_mul T (fun i => |c i|) _).symm
      _ ≤ (B : ℝ) * |c m| * (B : ℝ)^n :=
        mul_le_mul_of_nonneg_right hCB (by positivity)
      _ = |c m| * (B : ℝ)^(n+1) := by rw [pow_succ]; ring

end Kimberling

/- Section Bounds -/

namespace Kimberling

/-- For nonzero slope, an exponential bound for the floors also bounds
the corresponding indices, after enlarging the base. -/
theorem bound_indices {r : ℝ} (hr : r ≠ 0) {n : ℕ → ℕ} {u : ℕ → ℤ}
    (eq : ∀ i, ⌊(n i : ℝ) * r⌋ = u i) {K : ℕ} (hK : 2 ≤ K)
    (hu : ∀ i, |(u i : ℝ)| ≤ (K : ℝ)^(i+1)) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ i, n i ≤ B^(i+1) ∧ (u i).natAbs ≤ B^(i+1) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 : ℝ) (2 / |r|))
  obtain ⟨hM1, hMr⟩ := max_le_iff.mp hM.le
  have hMn : 1 ≤ M := by exact_mod_cast hM1
  have hKM : K ≤ M * K := by simpa using Nat.mul_le_mul_right K hMn
  have hrp := abs_pos.mpr hr
  have hMr' : 2 ≤ (M : ℝ) * |r| := (div_le_iff₀ hrp).mp hMr
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  refine ⟨M * K, hK.trans hKM, fun i => ?_⟩
  have hp : 1 ≤ (K : ℝ) ^ (i+1) := one_le_pow₀ hK1
  have hMp : (M : ℝ) ≤ (M : ℝ) ^ (i+1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ hM1 (show 1 ≤ i+1 by omega))
  have hf : |(n i : ℝ) * r| ≤ |(u i : ℝ)| + 1 := by
    have hl := Int.floor_le ((n i : ℝ) * r)
    have hh := Int.lt_floor_add_one ((n i : ℝ) * r)
    rw [eq i] at hl hh
    exact abs_le.mpr ⟨by linarith [neg_le_abs (u i : ℝ)],
      by linarith [le_abs_self (u i : ℝ)]⟩
  constructor
  · have hb : (n i : ℝ) ≤ ((M : ℝ) * K) ^ (i+1) := by
      apply le_of_mul_le_mul_right _ hrp
      calc
        (n i : ℝ) * |r| = |(n i : ℝ) * r| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ n i by positivity)]
        _ ≤ |(u i : ℝ)| + 1 := hf
        _ ≤ 2 * (K : ℝ) ^ (i+1) := by linarith [hu i]
        _ ≤ ((M : ℝ) * |r|) * (K : ℝ) ^ (i+1) :=
          mul_le_mul_of_nonneg_right hMr' (by positivity)
        _ ≤ ((M : ℝ) ^ (i+1) * |r|) * (K : ℝ) ^ (i+1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMp (abs_nonneg _))
            (by positivity)
        _ = ((M : ℝ) * K) ^ (i+1) * |r| := by rw [mul_pow]; ring
    exact_mod_cast hb
  · have hb : ((u i).natAbs : ℝ) ≤ (K : ℝ) ^ (i+1) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hu i
    have hi : (u i).natAbs ≤ K ^ (i+1) := by exact_mod_cast hb
    exact hi.trans (Nat.pow_le_pow_left hKM _)

end Kimberling

/- Section Prefix -/

/-! The infinite sequence is recovered from mutually unrelated finite
witnesses.  Both indices and words use zero-based offsets. The Beatty
sequence itself is sampled only at strictly positive integer indices. -/
namespace Kimberling

def Special (r : ℝ) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧
    Recurrent (fun i => ⌊(n i : ℝ)*r⌋)

/-- A hit on the upper endpoint of a closed interval implies a rational
slope. All integral multiples of its denominator give an arithmetic progression. -/
theorem rational_case {r : ℝ} {m : ℕ} {p : ℤ} (hm : 0 < m)
    (h : (m : ℝ)*r = (p : ℝ)) : Special r := by
  refine ⟨fun j => (j+1)*m, fun i j hij => Nat.mul_lt_mul_of_pos_right
    (Nat.succ_lt_succ hij) hm, fun i => Nat.mul_pos (Nat.succ_pos i) hm, ?_⟩
  have eq (j : ℕ) : ⌊(((j+1)*m : ℕ) : ℝ)*r⌋ = ((j:ℤ)+1)*p := by
    rw [Nat.cast_mul, mul_assoc, h]
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  refine ⟨2, ![(1:ℝ),-2,1], ?_, fun j => ?_⟩
  · intro he
    have := congrFun he 0
    norm_num at this
  · simp only [eq]
    simp [Fin.sum_univ_succ]
    ring

def Fits (r : ℝ) (v : ℤ) (m : ℕ) : Prop :=
  (v : ℝ) ≤ (m : ℝ)*r ∧ (m : ℝ)*r ≤ (v : ℝ) + 1

def Trace (r : ℝ) (u : ℕ → ℤ) (n : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i < k, 0 < n i ∧ Fits r (u i) (n i)) ∧
  ∀ i j : ℕ, i < j → j < k → n i < n j

/-- The earliest possible final index of each prefix is automatically
strictly increasing. Hence no compactness assumption on the indices is needed. -/
theorem assemble {r : ℝ} {u : ℕ → ℤ} (h : ∀ k, ∃ n, Trace r u n k)
    (hu : Recurrent u) : Special r := by
  classical
  have hh (j : ℕ) : ∃ m, ∃ n : ℕ → ℕ, Trace r u n (j+1) ∧ n j = m := by
    obtain ⟨n, hn⟩ := h (j+1)
    exact ⟨n j, n, hn, rfl⟩
  let a (j : ℕ) := Nat.find (hh j)
  have ha (j : ℕ) : ∃ n : ℕ → ℕ, Trace r u n (j+1) ∧ n j = a j := Nat.find_spec (hh j)
  have mono : StrictMono a := by
    intro i j hij
    obtain ⟨n, hn, e⟩ := ha j
    have hni : Trace r u n (i+1) := by
      exact ⟨fun t ht => hn.1 t (by omega), fun t s ts hs => hn.2 t s ts (by omega)⟩
    rw [← e]
    exact lt_of_le_of_lt (Nat.find_min' (hh i) ⟨n, hni, rfl⟩) (hn.2 i j hij (by omega))
  have valid (j : ℕ) : 0 < a j ∧ Fits r (u j) (a j) := by
    obtain ⟨n, hn, e⟩ := ha j
    rw [← e]
    exact hn.1 j (by omega)
  by_cases endpoint : ∃ j, (a j : ℝ)*r = (u j : ℝ) + 1
  · obtain ⟨j, hj⟩ := endpoint
    apply rational_case (p := u j + 1) (valid j).1
    push_cast
    exact hj
  · have eq : (fun i => ⌊(a i : ℝ)*r⌋) = u := by
      funext i
      exact Int.floor_eq_iff.mpr ⟨(valid i).2.1, (valid i).2.2.lt_of_ne
        (fun he => endpoint ⟨i,he⟩)⟩
    exact ⟨a, mono, fun j => (valid j).1, eq.symm ▸ hu⟩

theorem dep_cut {u : ℕ → ℤ} {d N M : ℕ} (h : Dep u d N) (le : M ≤ N) : Dep u d M := by
  obtain ⟨c, hc, z⟩ := h
  exact ⟨c, hc, fun j hj => z j (lt_of_lt_of_le hj le)⟩

theorem dep_copy {u v : ℕ → ℤ} {d N : ℕ} (h : Dep u d N)
    (e : ∀ i < N+d, u i = v i) : Dep v d N := by
  obtain ⟨c, hc, z⟩ := h
  refine ⟨c, hc, fun j hj => ?_⟩
  rw [← z j hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e (j + i.val) (by omega)]

/-- The finite witnesses are not assumed to agree at any two lengths. -/
theorem extract_word {d B : ℕ} {v : ℕ → ℕ → ℤ}
    (h : ∀ k, Dep (v k) d (k + 2*d))
    (bd : ∀ k i, i < 2*d → (v k i).natAbs ≤ B^(i+1)) :
    ∃ u : ℕ → ℤ, Recurrent u ∧ ∀ L, ∃ k, L ≤ k ∧ ∀ i < L, v k i = u i := by
  classical
  let code (k : ℕ) (i : Fin (2*d)) : Set.Icc (-(B^(i.val+1) : ℕ) : ℤ) (B^(i.val+1) : ℕ) :=
    ⟨v k i.val, by
      have t := bd k i.val i.isLt
      simp only [Set.mem_Icc]
      omega⟩
  obtain ⟨x, hx⟩ := Finite.exists_infinite_fiber code
  have freq : ∀ L : ℕ, ∃ k, code k = x ∧ L < k := by
    intro L
    have hinf : (code ⁻¹' {x}).Infinite := Set.infinite_coe_iff.mp hx
    obtain ⟨k, hk, hl⟩ := hinf.exists_gt L
    exact ⟨k, hk, hl⟩
  choose f hf gt using freq
  let u : ℕ → ℤ := fun i => v (f i) i
  have agree (L : ℕ) : ∀ i < L, v (f L) i = u i := by
    intro i hi
    refine stabilize (dep_cut (h (f L)) (M := i+1) (by have := gt L; omega))
      (dep_cut (h (f i)) (by have := gt i; omega)) ?_ i (by omega)
    intro j hj
    exact congrArg Subtype.val (congrFun ((hf L).trans (hf i).symm) ⟨j, hj⟩)
  refine ⟨u, recurrent_of_dep (d := d) ?_, fun L => ⟨f L, (gt L).le, agree L⟩⟩
  intro N
  exact dep_copy (dep_cut (h (f (N+d))) (M := N) (by have := gt (N+d); omega)) (agree (N+d))

end Kimberling

/- Section Hankel -/

/-! Exact finite Hankel rank tests for Kimberling's Problem 23. -/

namespace Kimberling

/-- The first N overlapping windows, each of length d+1. -/
def hankel (u : ℕ → ℤ) (d N : ℕ) : Matrix (Fin N) (Fin (d+1)) ℝ :=
  Matrix.of fun j i => (u (j.val + i.val) : ℝ)

theorem rank_iff {u : ℕ → ℤ} {d N : ℕ} :
    (hankel u d N).rank ≤ d ↔ Dep u d N := by
  let A := hankel u d N
  have ht := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at ht
  have step : A.rank ≤ d ↔ A.mulVecLin.ker ≠ ⊥ := by
    change Module.finrank ℝ A.mulVecLin.range ≤ d ↔ _
    rw [ne_eq, ← Submodule.finrank_eq_zero]
    omega
  rw [step, Submodule.ne_bot_iff]
  have mem (c : Fin (d+1) → ℝ) : c ∈ A.mulVecLin.ker ↔
      ∀ j : ℕ, j < N → ∑ i : Fin (d+1), c i * (u (j + i.val) : ℝ) = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    simp only [Matrix.mulVec, dotProduct, A, hankel, Matrix.of_apply,
      Pi.zero_apply, mul_comm, Fin.forall_iff]
  simp only [Dep, mem, and_comm]

end Kimberling

/- Section Gram -/

/-!
An exact integer test and a coefficient field observation for
Kimberling's Problem 23. The real Hankel rank bound can be decided by one
integer determinant. A recurrence with arbitrary real coefficients can
always be expressed by a nonzero annihilating polynomial with integer
coefficients for these integer sequences.
-/

namespace Kimberling

def intHankel (u : ℕ → ℤ) (d N : ℕ) : Matrix (Fin N) (Fin (d+1)) ℤ :=
  Matrix.of fun j i => u (j.val + i.val)

/-- A single signed integer. The number of rows N can be smaller than d+1. -/
def gramDet (u : ℕ → ℤ) (d N : ℕ) : ℤ :=
  ((intHankel u d N).transpose * intHankel u d N).det

private theorem gram_cast (u : ℕ → ℤ) (d N : ℕ) :
    ((intHankel u d N).transpose * intHankel u d N).map (Int.castRingHom ℝ) =
      (hankel u d N).transpose * hankel u d N := by
  rw [Matrix.map_mul]
  rfl

private theorem gram_ker {u : ℕ → ℤ} {d N : ℕ} (b : Fin (d+1) → ℝ) :
    ((hankel u d N).transpose * hankel u d N).mulVec b = 0 ↔
      ∀ j : ℕ, j < N → ∑ i : Fin (d+1), b i * (u (j + i.val) : ℝ) = 0 := by
  rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker,
      Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, funext_iff]
  simp only [Matrix.mulVec, dotProduct, hankel, Matrix.of_apply, Pi.zero_apply,
    mul_comm, Fin.forall_iff]

theorem gram_iff {u : ℕ → ℤ} {d N : ℕ} : gramDet u d N = 0 ↔ Dep u d N := by
  rw [← Int.cast_eq_zero (α := ℝ)]
  change Int.castRingHom ℝ ((intHankel u d N).transpose * intHankel u d N).det = 0 ↔ _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, gram_cast, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [gram_ker, Dep]

theorem gram_rank_iff {u : ℕ → ℤ} {d N : ℕ} :
    gramDet u d N = 0 ↔ (hankel u d N).rank ≤ d :=
  gram_iff.trans rank_iff.symm

private theorem finite_int_relation {u : ℕ → ℤ} {d N : ℕ} (h : Dep u d N) :
    ∃ c : Fin (d+1) → ℤ, c ≠ 0 ∧
      ∀ j : ℕ, j < N → ∑ i : Fin (d+1), (c i : ℝ) * (u (j + i.val) : ℝ) = 0 := by
  have hg := gram_iff.mpr h
  unfold gramDet at hg
  obtain ⟨c, hc, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hg
  refine ⟨c, hc, (gram_ker _).mp ?_⟩
  rw [← gram_cast]
  funext j
  have hj := congrArg (fun v : Fin (d+1) → ℤ => (v j : ℝ)) he
  simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_sum, Int.cast_mul,
    Int.cast_zero, Matrix.map_apply, Int.coe_castRingHom] using hj

/-- A real linear recurrence on integer terms admits an integer
annihilator of no greater degree. It need not be monic here. -/
theorem integer_annihilator {u : ℕ → ℤ} (h : Recurrent u) :
    ∃ d : ℕ, ∃ c : Fin (d+1) → ℤ, c ≠ 0 ∧
      ∀ j : ℕ, ∑ i : Fin (d+1), c i * u (j + i.val) = 0 := by
  obtain ⟨d, a, ha, he⟩ := h
  have hu : ∀ N, Dep u d N := fun _ => ⟨a, ha, fun j _ => he j⟩
  obtain ⟨c, hc, hc'⟩ := finite_int_relation (hu d)
  have nonzero : (fun i => (c i : ℝ)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact Function.ne_iff.mpr ⟨i, Int.cast_ne_zero.mpr hi⟩
  refine ⟨d, c, hc, fun j => ?_⟩
  rw [← Int.cast_eq_zero (α := ℝ), Int.cast_sum]
  simp only [Int.cast_mul]
  exact annihilator_of_dep hu nonzero hc' j

theorem recurrent_int_iff {u : ℕ → ℤ} : Recurrent u ↔
    ∃ d : ℕ, ∃ c : Fin (d+1) → ℤ, c ≠ 0 ∧
      ∀ j : ℕ, ∑ i : Fin (d+1), c i * u (j + i.val) = 0 := by
  refine ⟨integer_annihilator, ?_⟩
  rintro ⟨d, c, hc, he⟩
  refine ⟨d, fun i => (c i : ℝ), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact Function.ne_iff.mpr ⟨i, Int.cast_ne_zero.mpr hi⟩
  · intro j
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero]
      using congrArg (fun z : ℤ => (z : ℝ)) (he j)

end Kimberling

/- Section Monic -/

/-!
Coefficient conventions for Kimberling's Problem 23.

Every integer sequence with a nontrivial homogeneous recurrence over the
reals also has a forward recurrence with integer coefficients. The order
may increase. We use the ascending chain condition for submodules of
a finite free ℤ-module, then finite-window rigidity.
-/

namespace Kimberling

/-- A recurrence solved for the newest term, with strictly positive order
and integer coefficients. -/
def MonicRec (u : ℕ → ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : Fin n → ℤ,
    ∀ j : ℕ, u (j + n) = ∑ i : Fin n, c i * u (j + i.val)

private theorem finite_windows {k : ℕ} (w : ℕ → Fin k → ℤ) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Fin n → ℤ, ∑ i, c i • w i.val = w n := by
  let V : ℕ →o Submodule ℤ (Fin k → ℤ) :=
    { toFun := fun n => Submodule.span ℤ (Set.range fun i : Fin n => w i.val)
      monotone' := by
        intro n m h
        refine Submodule.span_mono ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castLE h, rfl⟩ }
  obtain ⟨t, h⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance V
  have hs : w (t+1) ∈ V (t+1) := by
    rw [← h (t+1) (by omega), h (t+2) (by omega)]
    exact Submodule.subset_span ⟨Fin.last (t+1), rfl⟩
  exact ⟨t+1, by omega, (Submodule.mem_span_range_iff_exists_fun ℤ
    (v := fun i : Fin (t+1) => w i.val)).mp hs⟩

theorem monic_of_recurrent {u : ℕ → ℤ} (h : Recurrent u) : MonicRec u := by
  obtain ⟨d, a, ha, he⟩ := h
  let w := fun j (k : Fin (2*d)) => u (k.val + j)
  obtain ⟨n, hn, c, hc⟩ := finite_windows w
  let f := fun t => u (t+n)
  let g := fun t => ∑ i : Fin n, c i * u (t+i.val)
  have hprefix : ∀ j < 2*d, f j = g j := by
    intro j hj
    have e := congrFun hc ⟨j, hj⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, g, w] using e.symm
  have hf (N : ℕ) : Dep f d N := by
    refine ⟨a, ha, fun j _ => ?_⟩
    simpa only [f, Nat.add_right_comm j n] using he (j+n)
  have hg (N : ℕ) : Dep g d N := by
    refine ⟨a, ha, fun j _ => ?_⟩
    simp only [g, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e := mul_eq_zero_of_right (c i : ℝ) (he (j + i.val))
    rw [Finset.mul_sum] at e
    refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) e
    rw [Nat.add_right_comm j l.val i.val, mul_left_comm]
  exact ⟨n, hn, c, fun j => stabilize (hf (j+1)) (hg (j+1)) hprefix j (by omega)⟩

theorem recurrent_monic_iff {u : ℕ → ℤ} : Recurrent u ↔ MonicRec u := by
  refine ⟨monic_of_recurrent, ?_⟩
  rintro ⟨n, _, c, hc⟩
  let a : Fin (n+1) → ℤ := Fin.snoc (α := fun _ => ℤ) c (-1)
  refine recurrent_int_iff.mpr ⟨n, a, ?_, fun j => ?_⟩
  · intro h
    have e := congrFun h (Fin.last n)
    simp [a] at e
  · rw [Fin.sum_univ_castSucc]
    simp only [a, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
      Fin.val_last, neg_one_mul]
    rw [← hc j, add_neg_cancel]

end Kimberling

/- Section SpecialNumbers -/

/-!
# Clark Kimberling, Special Numbers, Problem 23

An exact all-real characterization using finite, independently chosen words.
At fixed d, B, N, the candidate set is finite. A candidate contributes the
intersection of finitely many closed intervals with rational endpoints.
The closed upper endpoint is intentional. If it is attained, the slope
is rational and a different arithmetic progression always works.

Source: https://faculty.evansville.edu/ck6/integer/unsolved.html (problem 23)
-/
namespace Kimberling

/-- A finite word encodes a signed integer and an index in each slot.
The zero index is ruled out by the validity test. -/
abbrev Packet (B L : ℕ) :=
  (i : Fin L) → Set.Icc (-(B^(i.val+1) : ℕ) : ℤ) (B^(i.val+1) : ℕ) ×
    Fin (B^(i.val+1) + 1)

example (B L : ℕ) : Finite (Packet B L) := inferInstance

variable {B L : ℕ}

/-- Total functions padded with zero for use by the finite matrix and inequalities. -/
def word (p : Packet B L) (i : ℕ) : ℤ :=
  if h : i < L then (p ⟨i,h⟩).1.val else 0

def idx (p : Packet B L) (i : ℕ) : ℕ :=
  if h : i < L then (p ⟨i,h⟩).2.val else 0

/-- All conditions except the closed intervals depend on integers alone. -/
def Pass (r : ℝ) (B d N : ℕ) : Prop :=
  ∃ p : Packet B (N+d),
    gramDet (word p) d N = 0 ∧ Trace r (word p) (idx p) (N+d)

/-- Package a finite piece of an infinite witness. -/
theorem pack {r : ℝ} {u : ℕ → ℤ} {n : ℕ → ℕ} {d N : ℕ}
    (bounds : ∀ i, n i ≤ B^(i+1) ∧ (u i).natAbs ≤ B^(i+1))
    (h : Dep u d N) (t : Trace r u n (N+d)) : Pass r B d N := by
  let p : Packet B (N+d) := fun i =>
    (⟨u i.val, by
      have := (bounds i.val).2
      simp only [Set.mem_Icc]
      omega⟩, ⟨n i.val, Nat.lt_succ_of_le (bounds i.val).1⟩)
  have w (i : ℕ) (hi : i < N+d) : word p i = u i := by simp [word, hi, p]
  have q (i : ℕ) (hi : i < N+d) : idx p i = n i := by simp [idx, hi, p]
  refine ⟨p, gram_iff.mpr (dep_copy h (fun i hi => (w i hi).symm)), ?_, ?_⟩
  · intro i hi
    rw [w i hi, q i hi]
    exact t.1 i hi
  · intro i j hij hj
    rw [q i (by omega), q j hj]
    exact t.2 i j hij hj

theorem forward {r : ℝ} (hr : Special r) : ∃ B d : ℕ, 2 ≤ B ∧ ∀ N, Pass r B d N := by
  by_cases z : r = 0
  · subst r
    refine ⟨2, 0, le_rfl, fun N => pack (u := fun _ => 0) (n := fun i => i+1) ?_ ?_ ?_⟩
    · intro i
      exact ⟨(Nat.lt_two_pow_self (n:=i+1)).le, by simp⟩
    · exact ⟨fun _ => 1, fun e => by simpa using congrFun e 0, fun j _ => by simp⟩
    · exact ⟨fun i _ => ⟨Nat.succ_pos i, by simp [Fits]⟩, fun _ _ hij _ => Nat.succ_lt_succ hij⟩
  obtain ⟨n, hn, pos, d, c, hc, hrec⟩ := hr
  let u := fun i => ⌊(n i : ℝ)*r⌋
  obtain ⟨K, hK, hu⟩ := exp_growth (u := u) hc hrec
  obtain ⟨B, hB, bounds⟩ := bound_indices (u := u) (n := n) z (fun _ => rfl) hK hu
  refine ⟨B, d, hB, fun N => pack bounds ⟨c, hc, fun j _ => hrec j⟩ ?_⟩
  exact ⟨fun i _ => ⟨pos i, Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
    fun _ _ hij _ => hn hij⟩

/-- A rank test for each length separately implies one infinite recurrence.
There is no compatibility or common coefficient hypothesis across lengths. -/
theorem reverse {r : ℝ} {B d : ℕ} (h : ∀ N, Pass r B d N) : Special r := by
  classical
  choose p hp ht using (fun k : ℕ => h (k + 2*d))
  let v := fun k => word (p k)
  have bd (k i : ℕ) (hi : i < 2*d) : (v k i).natAbs ≤ B^(i+1) := by
    have lt : i < k+2*d+d := by omega
    have he := ((p k ⟨i,lt⟩).1).property
    simp only [Set.mem_Icc] at he
    simp only [v, word, dif_pos lt]
    change -(B^(i+1) : ℕ) ≤ ((p k ⟨i,lt⟩).1).val ∧
      ((p k ⟨i,lt⟩).1).val ≤ (B^(i+1) : ℕ) at he
    omega
  obtain ⟨u, recu, hu⟩ := extract_word (v := v) (d := d) (B := B)
    (fun k => gram_iff.mp (hp k)) bd
  refine assemble ?_ recu
  intro L
  obtain ⟨k, hk, e⟩ := hu L
  refine ⟨idx (p k), ?_, fun i j hij hj => (ht k).2 i j hij (by omega)⟩
  intro i hi
  rw [← e i hi]
  exact (ht k).1 i (by omega)

/-- The main necessary and sufficient condition for every real slope. -/
theorem characterization (r : ℝ) :
    Special r ↔ ∃ B d : ℕ, 2 ≤ B ∧ ∀ N, Pass r B d N :=
  ⟨forward, fun ⟨_, _, _, h⟩ => reverse h⟩

end Kimberling

/- Section Approx -/

namespace Kimberling

/-- Choose a shift which can be repeated d times without exhausting the margin. -/
theorem small_shift {r ε : ℝ} (hr : 1 < r) (he : 0 < ε) (d : ℕ) :
    ∃ k h : ℕ, 0 < k ∧ 0 < h ∧ (d : ℝ)*|(k : ℝ)*r - h| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ)/ε)
  have hh := (div_lt_iff₀ he).mp hN
  have hn : 0 < N := by
    have hp : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast hp
  obtain ⟨j,k,hk,_,h⟩ := Real.exists_int_int_abs_mul_sub_le r hn
  have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have hj : 0 < (j : ℝ) := by
    have hl : 1 / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
      linarith
    have hlt := (abs_lt.mp (h.trans_lt hl)).2
    nlinarith
  have hjp : 0 < j := by exact_mod_cast hj
  refine ⟨k.toNat, j.toNat, by omega, by omega, ?_⟩
  rw [show (k.toNat : ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk.le,
      show (j.toNat : ℝ) = j by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ j by exact_mod_cast hj.le)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)) ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

end Kimberling

/- Section Blocks -/

/-!
Arithmetic blocks with geometric starting points.
Each block has d entries, spaced by h. For fixed b the exponential
growth factor per term can be made arbitrarily close to one by
increasing d. None of the recurrence arguments require monotonicity.
-/

namespace Kimberling

def block (b Q h d n : ℕ) : ℕ :=
  Q * b^(n/d) + (n%d)*h

/-- The annihilating polynomial is (X^d - 1)(X^d - b). -/
theorem block_identity {b Q h d : ℕ} (hd : 0 < d) (n : ℕ) :
    block b Q h d (n + 2*d) + b * block b Q h d n =
      (b+1) * block b Q h d (n+d) := by
  rw [two_mul d, ← Nat.add_assoc n d d]
  simp only [block, Nat.add_mod_right, Nat.add_div_right _ hd, pow_succ]
  ring

theorem block_recurrent {b Q h d : ℕ} (hd : 0 < d) :
    Recurrent (fun n => (block b Q h d n : ℤ)) := by
  let z : Fin (2*d) := ⟨0, by omega⟩
  let m : Fin (2*d) := ⟨d, by omega⟩
  let c : Fin (2*d) → ℤ :=
    fun i => (if i = z then -(b : ℤ) else 0) + (if i = m then (b : ℤ)+1 else 0)
  refine recurrent_monic_iff.mpr ⟨2*d, by omega, c, fun n => ?_⟩
  simp only [c, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, z, m, Nat.add_zero]
  have e := congrArg (fun x : ℕ => (x : ℤ))
    (block_identity (b := b) (Q := Q) (h := h) hd n)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at e
  rw [neg_mul, add_comm (-( (b : ℤ) * _)), ← sub_eq_add_neg, ← add_mul]
  exact eq_sub_of_add_eq e

theorem block_mono {b Q h d : ℕ} (hd : 0 < d) (hb : 2 ≤ b) (hh : 0 < h)
    (hQ : d*h < Q) : StrictMono (block b Q h d) := by
  intro i j hij
  unfold block
  rcases (Nat.div_le_div_right (c := d) hij.le).eq_or_lt with e | lt
  · have a := Nat.mod_add_div i d
    have b' := Nat.mod_add_div j d
    rw [e] at a ⊢
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hh) _
  · have p : b^(i/d)+1 ≤ b^(j/d) := Nat.pow_lt_pow_right hb lt
    have q := Nat.mul_le_mul_left Q p
    rw [Nat.mul_add, Nat.mul_one] at q
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt i hd) hh
    omega

theorem block_bound {b Q h d : ℕ} (hd : 0 < d) (hb : 2 ≤ b) (hh : 0 < h)
    (hQ : d*h < Q) (n : ℕ) : block b Q h d n ≤ 2*Q*b^(n/d) := by
  have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt n hd) hh
  have hpow := Nat.mul_le_mul_left Q (Nat.one_le_pow (n/d) b (by omega))
  rw [Nat.mul_one] at hpow
  rw [block, Nat.mul_assoc 2 Q]
  omega

end Kimberling

/- Section Slow -/

/-!
# Slow recurrent subsequences by inserting arithmetic blocks

A geometric progression whose floor errors stay uniformly inside (0,1)
can be expanded into recurrent subsequences bounded by C·sⁿ for *any*
s > 1.  The subsequence may depend on s. No claim is made that its
successive quotients converge.
-/

namespace Kimberling

def Room (r : ℝ) (b Q : ℕ) (ε : ℝ) : Prop :=
  ∀ j : ℕ, ∃ m : ℕ, ε ≤ (m : ℝ)*r - (Q : ℝ)*b^j ∧
    (m : ℝ)*r - (Q : ℝ)*b^j ≤ 1-ε

def Slow (r : ℝ) : Prop :=
  ∀ s : ℝ, 1 < s → ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧
    MonicRec (fun i => ⌊(n i : ℝ)*r⌋) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ i, |(⌊(n i : ℝ)*r⌋ : ℝ)| ≤ C*s^i

theorem slow_special {r : ℝ} (h : Slow r) : Special r := by
  obtain ⟨n, hn, hp, hw, _⟩ := h 2 (by norm_num)
  exact ⟨n, hn, hp, recurrent_monic_iff.mpr hw⟩

theorem slow_growth {r ε : ℝ} {b Q : ℕ} (hr : 1 < r) (hb : 2 ≤ b)
    (hQ : 0 < Q) (he : 0 < ε) (room : Room r b Q ε) : Slow r := by
  intro s hs
  obtain ⟨d, hsd⟩ := pow_unbounded_of_one_lt (b : ℝ) hs
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega, pow_zero] at hsd
    have : 2 ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  obtain ⟨k,h,_,hh,hsmall⟩ := small_shift hr he d
  let l := d*h
  let A := Q*b^l
  have hA : d*h < A := by
    calc
      d*h < 2^l := Nat.lt_two_pow_self
      _ ≤ b^l := Nat.pow_le_pow_left hb l
      _ ≤ A := Nat.le_mul_of_pos_left _ hQ
  have hAp : 0 < A := by omega
  choose m hm using room
  let n : ℕ → ℕ := fun i => m (l+i/d) + (i%d)*k
  have hit (i : ℕ) : ⌊(n i : ℝ)*r⌋ = (block b A h d i : ℤ) := by
    have ht : ((i%d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt i hd).le
    have hrep : |((i%d : ℕ) : ℝ)*((k:ℝ)*r-h)| < ε := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) hsmall
    have hmain := hm (l+i/d)
    rw [pow_add] at hmain
    have hsides := abs_lt.mp hrep
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_natCast]
    dsimp only [block, n, A]
    push_cast
    constructor <;> linarith only [hmain.1, hmain.2, hsides.1, hsides.2]
  have hn : StrictMono n := by
    intro i j hij
    by_contra! hji
    have e := Int.floor_mono (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr hji) (show 0 ≤ r by linarith))
    rw [hit, hit] at e
    exact (not_le_of_gt (block_mono hd hb hh hA hij)) (by exact_mod_cast e)
  have hp (i : ℕ) : 0 < n i := by
    have ht := hit i
    by_contra! hle
    rw [show n i = 0 by omega] at ht
    have hbp : 0 < b := by omega
    have hv : 0 < block b A h d i := by unfold block; positivity
    simp only [Nat.cast_zero, zero_mul, Int.floor_zero] at ht
    omega
  have valid : MonicRec (fun i => ⌊(n i : ℝ)*r⌋) := by
    simp only [hit]
    exact monic_of_recurrent (block_recurrent hd)
  refine ⟨n, hn, hp, valid, 2*A, by positivity, ?_⟩
  intro i
  rw [hit, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have h₁ : (block b A h d i : ℝ) ≤ 2*A*(b : ℝ)^(i/d) := by
    exact_mod_cast block_bound hd hb hh hA i
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    (b : ℝ)^(i/d) ≤ (s^d)^(i/d) := pow_le_pow_left₀ (Nat.cast_nonneg _) hsd.le _
    _ = s^(i/d*d) := by rw [← pow_mul, Nat.mul_comm d]
    _ ≤ s^i := pow_le_pow_right₀ hs.le (Nat.div_mul_le_self i d)

end Kimberling

/- Section Holes -/

namespace Kimberling

/-- The first scale at which an interval sees two integer spacings
overshoots the threshold by at most the ratio bound. -/
theorem first_scale {q : ℕ → ℕ} (hq : StrictMono q) {K : ℕ} (hK : 1 ≤ K)
    (step : ∀ n, q (n + 1) ≤ K * q n)
    {L : ℝ} (hL : 0 < L) (h0 : (q 0 : ℝ) * L ≤ 2) :
    ∃ n, 2 ≤ (q n : ℝ) * L ∧ (q n : ℝ) * L ≤ 2 * (K : ℝ) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hex : ∃ j, 2 ≤ (q j : ℝ) * L := by
    obtain ⟨j, hj⟩ := exists_nat_gt (2 / L)
    have hqj : j ≤ q j := hq.id_le j
    exact ⟨j, (div_le_iff₀ hL).mp (hj.le.trans (by exact_mod_cast hqj))⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => linarith
  | succ j =>
    have hj : j < Nat.find hex := by omega
    have hp : (q j : ℝ) * L < 2 := lt_of_not_ge (Nat.find_min hex hj)
    have hs : (q (j + 1) : ℝ) ≤ (K : ℝ) * q j := by exact_mod_cast step j
    calc
      (q (j + 1) : ℝ) * L ≤ (K : ℝ) * q j * L :=
        mul_le_mul_of_nonneg_right hs hL.le
      _ = (K : ℝ) * ((q j : ℝ) * L) := mul_assoc _ _ _
      _ ≤ (K : ℝ) * 2 := mul_le_mul_of_nonneg_left hp.le (by positivity)
      _ = 2 * (K : ℝ) := mul_comm _ _

/-- In reciprocal coordinates, a bounded successive ratio forces an
interval of uniform relative length with a forbidden fractional part. -/
theorem interval_hole {q : ℕ → ℕ} (hq : StrictMono q) (hq0 : 0 < q 0)
    {K : ℕ} (hK : 1 ≤ K) (step : ∀ n, q (n + 1) ≤ K * q n)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℝ} (hab : 0 < b - a) (h0 : (q 0 : ℝ) * (b - a) ≤ 2) :
    ∃ (n : ℕ) (k : ℤ) (c e : ℝ),
      a ≤ c ∧ c < e ∧ e ≤ b ∧ δ * (b - a) / (8 * (K : ℝ)) ≤ e - c ∧
      ∀ t ∈ Set.Icc c e, (k : ℝ) < (q n : ℝ) * t ∧
        (q n : ℝ) * t < (k : ℝ) + δ := by
  obtain ⟨n, hlo, hhi⟩ := first_scale hq hK step hab h0
  let Q : ℝ := q n
  have hQ : 0 < Q := by
    change (0 : ℝ) < (q n : ℝ)
    exact_mod_cast (hq0.trans_le (hq.monotone (Nat.zero_le n)))
  let k : ℤ := ⌈Q * a⌉
  have hk : Q * a ≤ (k : ℝ) := Int.le_ceil _
  have hk' : (k : ℝ) < Q * a + 1 := Int.ceil_lt_add_one _
  change 2 ≤ Q * (b - a) at hlo
  change Q * (b - a) ≤ 2 * (K : ℝ) at hhi
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hden : 0 < 8 * (K : ℝ) := by positivity
  refine ⟨n, k, ((k : ℝ) + δ/4) / Q, ((k : ℝ) + 3*δ/4) / Q, ?_, ?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hQ).mpr
    linarith
  · exact (div_lt_div_iff_of_pos_right hQ).mpr (by linarith)
  · apply (div_le_iff₀ hQ).mpr
    linarith
  · rw [← sub_div, div_le_div_iff₀ hden hQ]
    nlinarith [mul_le_mul_of_nonneg_left hhi hδ.le]
  · intro t ht
    have hl := (div_le_iff₀ hQ).mp ht.1
    have hu := (le_div_iff₀ hQ).mp ht.2
    change (k : ℝ) < Q * t ∧ Q * t < (k : ℝ) + δ
    constructor <;> linarith

/-- If the fractional part of q t lies strictly between zero and δ and
t + δ ≤ 1, the Beatty sequence of slope 1/t misses q. -/
theorem excludes_floor {t δ : ℝ} {q : ℕ} {k : ℤ}
    (ht : 0 < t) (hδt : t + δ ≤ 1)
    (hlo : (k : ℝ) < (q : ℝ) * t) (hhi : (q : ℝ) * t < (k : ℝ) + δ)
    (n : ℕ) : ⌊(n : ℝ) / t⌋ ≠ (q : ℤ) := by
  intro he
  have hl := Int.floor_le ((n : ℝ) / t)
  have hu := Int.lt_floor_add_one ((n : ℝ) / t)
  rw [he, Int.cast_natCast] at hl hu
  have hkn : (k : ℝ) < n := hlo.trans_le ((le_div_iff₀ ht).mp hl)
  have hnk : (n : ℝ) < (k : ℝ) + 1 := by
    linarith [(div_lt_iff₀ ht).mp hu]
  have hl' : k < (n : ℤ) := by exact_mod_cast hkn
  have hu' : (n : ℤ) < k + 1 := by exact_mod_cast hnk
  omega

/-- A quantitative gap for simultaneous realization of all values of q
by a Beatty sequence, in the reciprocal-slope parameter. -/
theorem beatty_hole {q : ℕ → ℕ} (hq : StrictMono q) (hq0 : 0 < q 0)
    {K : ℕ} (hK : 1 ≤ K) (step : ∀ n, q (n + 1) ≤ K * q n)
    {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hb : b + δ ≤ 1)
    (hab : 0 < b - a) (h0 : (q 0 : ℝ) * (b - a) ≤ 2) :
    ∃ (j : ℕ) (c e : ℝ),
      a ≤ c ∧ c < e ∧ e ≤ b ∧ δ * (b - a) / (8 * (K : ℝ)) ≤ e - c ∧
      ∀ t ∈ Set.Icc c e, ∀ n : ℕ, ⌊(n : ℝ) / t⌋ ≠ (q j : ℤ) := by
  obtain ⟨j, k, c, e, hac, hce, heb, hw, hgap⟩ :=
    interval_hole hq hq0 hK step hδ (by linarith) hab h0
  refine ⟨j, c, e, hac, hce, heb, hw, ?_⟩
  intro t ht
  exact excludes_floor ((ha.trans_le hac).trans_le ht.1)
    (show t + δ ≤ 1 by linarith [ht.2]) (hgap t ht).1 (hgap t ht).2

end Kimberling

/- Section Separation -/

/-! Separation of reciprocal slopes for one increasing word with bounded jumps. -/

namespace Kimberling

/-- If the window width is less than 1/(R+1), distinct reciprocal slopes
fitting the same word are separated already at its first term. This result
does not require the word to satisfy a recurrence. -/
theorem reciprocal_separation {β R : ℝ} (_hβ : 0 < β) (hR : 1 ≤ R)
    (hsmall : (R + 1) * β < 1) {q : ℕ → ℕ} (hinc : StrictMono q)
    (hq : ∀ n, (q (n+1) : ℝ) ≤ R * (q n : ℝ))
    {t t' : ℝ} (hne : t ≠ t')
    (hw : ∀ n, ∃ a b : ℤ,
      (0 ≤ (a : ℝ) - (q n : ℝ) * t ∧ (a : ℝ) - (q n : ℝ) * t ≤ β) ∧
      (0 ≤ (b : ℝ) - (q n : ℝ) * t' ∧ (b : ℝ) - (q n : ℝ) * t' ≤ β)) :
    β < (q 0 : ℝ) * |t - t'| := by
  by_contra! h0
  have bound : ∀ n, (q n : ℝ) * |t - t'| ≤ β := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hstep : |(q (n+1) : ℝ) * t - (q (n+1) : ℝ) * t'| ≤ R * β := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine (mul_le_mul_of_nonneg_right (hq n) (abs_nonneg (t-t'))).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (zero_le_one.trans hR)
      obtain ⟨hlo, hhi⟩ := abs_le.mp hstep
      obtain ⟨a, b, ⟨ha, ha'⟩, hb, hb'⟩ := hw (n+1)
      have hab : (a : ℝ) < (b : ℝ) + 1 := by linarith only [ha', hb, hhi, hsmall]
      have hba : (b : ℝ) < (a : ℝ) + 1 := by linarith only [hb', ha, hlo, hsmall]
      have hab' : a < b + 1 := by exact_mod_cast hab
      have hba' : b < a + 1 := by exact_mod_cast hba
      have heq : a = b := by omega
      subst b
      rw [← abs_of_nonneg (Nat.cast_nonneg (q (n+1)) : (0 : ℝ) ≤ _),
          ← abs_mul, mul_sub]
      exact abs_le.mpr ⟨by linarith only [ha', hb], by linarith only [ha, hb']⟩
  have hd : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_gt (β / |t - t'|)
  have hmq : (m : ℝ) ≤ (q m : ℝ) := by exact_mod_cast hinc.id_le m
  exact (not_lt_of_ge (bound m)) ((div_lt_iff₀ hd).mp (hm.trans_le hmq))

end Kimberling

/- Section Countable -/

/-!
Countable reciprocal slopes for a given upper bound on successive ratios.

A code consists only of a length parameter d, a list of the first 2d
values and one index. In particular, real coefficients are never counted.
-/

namespace Kimberling

/-- Parameters t in (0, β] admitting a recurrent sequence of terms of
the Beatty sequence of slope 1/t with successive ratios bounded by R. -/
def RatioCap (β R : ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ t ≤ β ∧ ∃ q : ℕ → ℕ, StrictMono q ∧
    Recurrent (fun i => (q i : ℤ)) ∧
    (∀ i, (q (i+1) : ℝ) ≤ R * (q i : ℝ)) ∧
    ∀ i, ∃ m : ℕ, ⌊(m : ℝ) / t⌋ = (q i : ℤ)}

/-- The specialization to the interval (0,29/100] and doubling cap. -/
def FastCap : Set ℝ :=
  {t : ℝ | 0 < t ∧ t ≤ (0.29 : ℝ) ∧ ∃ q : ℕ → ℕ, StrictMono q ∧
    Recurrent (fun i => (q i : ℤ)) ∧ (∀ i, q (i+1) ≤ 2 * q i) ∧
    ∀ i, ∃ m : ℕ, ⌊(m : ℝ) / t⌋ = (q i : ℤ)}

private theorem index_window {t β : ℝ} {m q : ℕ}
    (ht : 0 < t) (hβ : t ≤ β) (h : ⌊(m : ℝ) / t⌋ = (q : ℤ)) :
    0 ≤ (m : ℝ) - (q : ℝ) * t ∧ (m : ℝ) - (q : ℝ) * t ≤ β := by
  rw [Int.floor_eq_iff, Int.cast_natCast, le_div_iff₀ ht, div_lt_iff₀ ht] at h
  rw [add_mul, one_mul] at h
  exact ⟨sub_nonneg.mpr h.1, by linarith only [h.2, hβ]⟩

private theorem prefix_rigidity {p q : ℕ → ℕ} {d e : ℕ}
    (hp : ∀ N, Dep (fun i => (p i : ℤ)) d N)
    (hq : ∀ N, Dep (fun i => (q i : ℤ)) e N)
    (hd : d = e)
    (hl : List.ofFn (fun i : Fin (2*d) => p i.val) =
          List.ofFn (fun i : Fin (2*e) => q i.val)) : p = q := by
  subst e
  have h := List.ofFn_injective hl
  funext j
  refine Int.ofNat_inj.mp (stabilize (hp (j+1)) (hq (j+1)) ?_ j (by omega))
  intro i hi
  exact Int.ofNat_inj.mpr (congrFun h ⟨i,hi⟩)

theorem countable_ratio_cap {β R : ℝ} (hβ : 0 < β) (hR : 1 ≤ R)
    (hsmall : (R+1)*β < 1) : (RatioCap β R).Countable := by
  classical
  choose q hq hrec hstep hm using
    (fun t : RatioCap β R => t.property.2.2)
  have deps (t : RatioCap β R) :
      ∃ d : ℕ, ∀ N, Dep (fun i => (q t i : ℤ)) d N := by
    obtain ⟨d, c, hc, he⟩ := hrec t
    exact ⟨d, fun _ => ⟨c, hc, fun j _ => he j⟩⟩
  choose d hd using deps
  choose m hm' using hm
  let code := fun t : RatioCap β R =>
    (d t, List.ofFn (fun i : Fin (2*d t) => q t i.val), m t 0)
  refine Set.countable_coe_iff.mp (Function.Injective.countable (f := code) ?_)
  intro t u htu
  obtain ⟨he, hlm⟩ := Prod.mk.inj htu
  obtain ⟨hl, hm0⟩ := Prod.mk.inj hlm
  have eq := prefix_rigidity (hd t) (hd u) he hl
  have window (x : RatioCap β R) (i : ℕ) :
      0 ≤ (m x i : ℝ) - (q x i : ℝ) * x.val ∧
      (m x i : ℝ) - (q x i : ℝ) * x.val ≤ β :=
    index_window x.property.1 x.property.2.1 (hm' x i)
  apply Subtype.ext
  by_contra hne
  have sep := reciprocal_separation hβ hR hsmall (hq t) (hstep t) hne
  have gap : β < (q t 0 : ℝ) * |t.val - u.val| := by
    apply sep
    intro i
    refine ⟨(m t i : ℤ), (m u i : ℤ), ?_, ?_⟩
    · simpa only [Int.cast_natCast] using window t i
    · simpa only [Int.cast_natCast, eq] using window u i
  have wt := window t 0
  have wu := window u 0
  rw [← eq, ← hm0] at wu
  apply (not_le_of_gt gap)
  rw [← abs_of_nonneg (Nat.cast_nonneg (q t 0) : (0 : ℝ) ≤ _),
    ← abs_mul, mul_sub]
  exact abs_le.mpr ⟨by linarith only [wt.2, wu.1], by linarith only [wt.1, wu.2]⟩

theorem countable_cap : FastCap.Countable := by
  refine Set.Countable.mono ?_ (countable_ratio_cap (β := 0.29) (R := 2)
    (by norm_num) (by norm_num) (by norm_num))
  rintro t ⟨ht, hb, q, hq, hrec, hstep, hm⟩
  exact ⟨ht, hb, q, hq, hrec, fun i => by exact_mod_cast hstep i, hm⟩

end Kimberling

/- Section Digits -/

namespace Kimberling

namespace Decimal

/-- Prefix of a decimal starting with 2 and continuing with digits 7 or 8. -/
def pref (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 2
  | j + 1 => 10 * pref f j + if f j then 8 else 7

noncomputable def lo (f : ℕ → Bool) (j : ℕ) : ℝ := ((pref f j : ℝ) + 0.76) / 10^(j+1)
noncomputable def hi (f : ℕ → Bool) (j : ℕ) : ℝ := ((pref f j : ℝ) + 0.9) / 10^(j+1)

theorem next_bounds (f : ℕ → Bool) (j : ℕ) :
    10 * (pref f j : ℝ) + 7 ≤ (pref f (j+1) : ℝ) ∧
    (pref f (j+1) : ℝ) ≤ 10 * (pref f j : ℝ) + 8 := by
  cases he : f j <;> simp [pref, he] <;> norm_num

theorem lo_mono (f : ℕ → Bool) : Monotone (lo f) := by
  refine monotone_nat_of_le_succ fun j => ?_
  unfold lo
  rw [pow_succ (10 : ℝ) (j+1), mul_comm ((10 : ℝ)^(j+1)) 10, ← div_div]
  exact div_le_div_of_nonneg_right (by linarith [(next_bounds f j).1]) (by positivity)

theorem hi_anti (f : ℕ → Bool) : Antitone (hi f) := by
  refine antitone_nat_of_succ_le fun j => ?_
  unfold hi
  rw [pow_succ (10 : ℝ) (j+1), mul_comm ((10 : ℝ)^(j+1)) 10, ← div_div]
  exact div_le_div_of_nonneg_right (by linarith [(next_bounds f j).2]) (by positivity)

theorem lo_le_hi (f : ℕ → Bool) (i j : ℕ) : lo f i ≤ hi f j := by
  calc
    lo f i ≤ lo f (max i j) := lo_mono f (le_max_left i j)
    _ ≤ hi f (max i j) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ hi f j := hi_anti f (le_max_right i j)

/-- The supremum is in every closed prefix interval. -/
noncomputable def value (f : ℕ → Bool) : ℝ := sSup (Set.range (lo f))

theorem value_bounds (f : ℕ → Bool) (j : ℕ) :
    lo f j ≤ value f ∧ value f ≤ hi f j := by
  have hu : ∀ x ∈ Set.range (lo f), x ≤ hi f j := by
    rintro _ ⟨i, rfl⟩
    exact lo_le_hi f i j
  exact ⟨le_csSup ⟨hi f j, hu⟩ (Set.mem_range_self j),
    csSup_le (Set.range_nonempty _) hu⟩

theorem scaled_bounds (f : ℕ → Bool) (j : ℕ) :
    (pref f j : ℝ) + 0.76 ≤ 10^(j+1) * value f ∧
    10^(j+1) * value f ≤ (pref f j : ℝ) + 0.9 := by
  obtain ⟨hl, hu⟩ := value_bounds f j
  have hp : (0 : ℝ) < 10^(j+1) := by positivity
  rw [mul_comm]
  exact ⟨(div_le_iff₀ hp).mp hl, (le_div_iff₀ hp).mp hu⟩

theorem pref_unique {f g : ℕ → Bool} (he : value f = value g) (j : ℕ) :
    pref f j = pref g j := by
  have hf := scaled_bounds f j
  have hg := scaled_bounds g j
  rw [he] at hf
  have hfg : (pref f j : ℝ) < (pref g j : ℝ) + 1 := by linarith
  have hgf : (pref g j : ℝ) < (pref f j : ℝ) + 1 := by linarith
  have h1 : pref f j < pref g j + 1 := by exact_mod_cast hfg
  have h2 : pref g j < pref f j + 1 := by exact_mod_cast hgf
  omega

theorem value_injective : Function.Injective value := by
  intro f g he
  funext j
  have h := pref_unique he (j+1)
  rw [pref, pref, pref_unique he j] at h
  cases hf : f j <;> cases hg : g j <;> simp [hf, hg] at h ⊢

end Decimal

/-- A continuum of real parameters with a uniform gap after each
positive power of ten. -/
theorem digit_family :
    ∃ t : (ℕ → Bool) → ℝ, Function.Injective t ∧
      ∀ f, (0.27 : ℝ) ≤ t f ∧ t f ≤ 0.29 ∧
        ∀ j : ℕ, ∃ m : ℕ, (0.1 : ℝ) ≤ (m : ℝ) - 10^(j+1) * t f ∧
          (m : ℝ) - 10^(j+1) * t f ≤ 0.24 := by
  refine ⟨Decimal.value, Decimal.value_injective, fun f => ?_⟩
  have h := Decimal.value_bounds f 0
  norm_num [Decimal.lo, Decimal.hi, Decimal.pref] at h
  refine ⟨by linarith, by linarith, fun j => ?_⟩
  have hj := Decimal.scaled_bounds f j
  refine ⟨Decimal.pref f j + 1, ?_, ?_⟩ <;> push_cast <;> linarith

end Kimberling

/- Section Contrast -/

/-!
# The growth contrast
For uncountably many r in (3,4), arbitrarily small exponential growth
bounds are available, yet EVERY recurrent subsequence has infinitely
many consecutive terms with the second greater than twice the first.
-/
namespace Kimberling

def Jumps (r : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, StrictMono n → (∀ i, 0 < n i) →
    Recurrent (fun i => ⌊(n i : ℝ) * r⌋) →
    ∀ N : ℕ, ∃ i ≥ N, 2*⌊(n i : ℝ)*r⌋ < ⌊(n (i+1) : ℝ)*r⌋

def ContrastSet : Set ℝ := {r | 3 < r ∧ r < 4 ∧ Slow r ∧ Jumps r}

theorem digit_slow {t : ℝ} (h1 : 0.27 ≤ t) (h2 : t ≤ 0.29)
    (hd : ∀ j : ℕ, ∃ m : ℕ, 0.1 ≤ (m:ℝ) - 10^(j+1)*t ∧
                             (m:ℝ) - 10^(j+1)*t ≤ 0.24) :
    3 < t⁻¹ ∧ t⁻¹ < 4 ∧ Slow t⁻¹ := by
  have ht : 0 < t := by linarith
  have ha : 3 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht]; linarith
  have hb : t⁻¹ < 4 := by rw [← one_div, div_lt_iff₀ ht]; linarith
  refine ⟨ha, hb, slow_growth (b := 10) (Q := 10) (ε := 0.05)
    (by linarith) (by decide) (by decide) (by norm_num) ?_⟩
  intro j
  obtain ⟨m, hm, hm'⟩ := hd j
  refine ⟨m, ?_⟩
  rw [pow_succ] at hm hm'
  rw [← div_eq_mul_inv, div_sub' ht.ne', le_div_iff₀ ht, div_le_iff₀ ht]
  push_cast
  constructor <;> linarith

theorem jumps_of_exclusion {t : ℝ} (hr : 3 < t⁻¹)
    (hx : ¬ ∃ q : ℕ → ℕ, StrictMono q ∧ Recurrent (fun i => (q i : ℤ)) ∧
      (∀ i, q (i+1) ≤ 2 * q i) ∧ ∀ i, ∃ m : ℕ, ⌊(m:ℝ) / t⌋ = (q i:ℤ)) :
    Jumps t⁻¹ := by
  intro n hn hp recu N
  by_contra! h
  apply hx
  let v := fun i => ⌊(n (N+i) : ℝ) * t⁻¹⌋
  let q := fun i => (v i).toNat
  have ht : 0 < t⁻¹ := by linarith
  have eq (i : ℕ) : (q i : ℤ) = v i := by
    apply Int.toNat_of_nonneg
    apply Int.floor_nonneg.mpr
    positivity
  have mono : StrictMono q := by
    intro i j hij
    have le := hn (Nat.add_lt_add_left hij N)
    have le' : (n (N+i) : ℝ) + 1 ≤ n (N+j) := by exact_mod_cast le
    have gap := mul_le_mul_of_nonneg_right le' ht.le
    have h₁ := Int.floor_le ((n (N+i):ℝ)*t⁻¹)
    have h₂ := Int.lt_floor_add_one ((n (N+j):ℝ)*t⁻¹)
    have hh : ((v i : ℤ) : ℝ) < (v j : ℝ) := by
      dsimp [v]
      linarith
    have hi : v i < v j := by exact_mod_cast hh
    rw [← eq i, ← eq j] at hi
    exact_mod_cast hi
  refine ⟨q, mono, ?_, ?_, fun i => ⟨n (N+i), by rw [eq, div_eq_mul_inv]⟩⟩
  · obtain ⟨d,c,hc,he⟩ := recu
    refine ⟨d,c,hc,fun j => ?_⟩
    simpa only [eq, v, Nat.add_assoc] using he (N+j)
  · intro i
    have hi : v (i+1) ≤ 2*v i := by
      simpa only [v, Nat.add_assoc] using h (N+i) (by omega)
    rw [← eq _, ← eq _] at hi
    exact_mod_cast hi

theorem bool_unct : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro hc
  obtain ⟨g,hg⟩ := Set.countable_iff_exists_subset_range.mp hc
  obtain ⟨i,e⟩ := hg (Set.mem_univ (fun j => !(g j j)))
  have hi := congrFun e i
  cases h : g i i <;> simp [h] at hi

theorem lift_uncountable {E : Set ℝ} (hc : E.Countable)
    {t : (ℕ → Bool) → ℝ} (ht : Function.Injective t)
    (hz : ∀ f, t f ∈ E ∨ (t f)⁻¹ ∈ ContrastSet) : ¬ ContrastSet.Countable := by
  intro h
  have inc : t '' Set.univ ⊆ E ∪ (Inv.inv '' ContrastSet) := by
    rintro _ ⟨f,_,rfl⟩
    rcases hz f with ha | ha
    · exact Or.inl ha
    · exact Or.inr ⟨_, ha, inv_inv _⟩
  exact bool_unct (Set.countable_of_injective_of_countable_image ht.injOn
    ((hc.union (h.image Inv.inv)).mono inc))
end Kimberling

/- Section Kimberling23 -/

namespace Kimberling

/-- The finite tests also characterize the forward, positive-order,
integer-coefficient version of Kimberling's question. -/
theorem monic_characterization (r : ℝ) :
    (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧
      MonicRec (fun i => ⌊(n i : ℝ)*r⌋)) ↔
    ∃ B d : ℕ, 2 ≤ B ∧ ∀ N, Pass r B d N := by
  rw [← characterization]
  simp only [Special, recurrent_monic_iff]

/-- For uncountably many slopes strictly between 3 and 4 there are
recurrent subsequences bounded by C·sⁿ for each s>1. Nevertheless every
recurrent subsequence of the same slope has infinitely many jumps by
a factor strictly larger than two. -/
theorem slow_but_jumps : ¬ ContrastSet.Countable := by
  obtain ⟨t, inj, h⟩ := digit_family
  apply lift_uncountable countable_cap inj
  intro f
  by_cases exc : t f ∈ FastCap
  · exact Or.inl exc
  obtain ⟨lo, hi, hd⟩ := h f
  obtain ⟨ha, hb, hc⟩ := digit_slow lo hi hd
  exact Or.inr ⟨ha, hb, hc, jumps_of_exclusion ha
    (fun hx => exc ⟨by linarith, hi, hx⟩)⟩

#print axioms characterization
#print axioms monic_characterization
#print axioms slow_but_jumps
#print axioms beatty_hole
#print axioms countable_ratio_cap
end Kimberling
