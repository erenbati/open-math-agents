import OMAStatements.S_oeis_a000579
import Mathlib.RingTheory.PowerSeries.WellKnown

-- Statement @Heart-galaxy; https://oeis.org/A000579.
-- First Lean proof @yuka30240 (platform credit, 2026-11-27).
-- Generating-function approach: X^3/(1-X)^7. The incumbent (blob
-- ceec06fa5dfc3f04667d251e0604e8ad81d8762d) uses weighted hockey-stick induction.
open Finset PowerSeries

private noncomputable def U (d : ℕ) := (invOneSubPow ℤ d).val
private def W : PowerSeries ℤ := mk fun n => (n : ℤ)
private noncomputable def c (n s : ℕ) (P : PowerSeries ℤ) : ℤ :=
  if s ≤ n then coeff (n-s) P else 0

private theorem uc (d n : ℕ) : coeff n (U (d+1)) = ((d+n).choose d : ℤ) := by
  rw [U,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk]

private theorem conv (n s : ℕ) (P : PowerSeries ℤ) :
    c n s (W * P) = ∑ x ∈ range (n+1), (x:ℤ) * c n (s+x) P := by
  by_cases h : s ≤ n
  · calc
      _ = ∑ x ∈ range (n-s+1), (x:ℤ) * c n (s+x) P := by
        rw [c, if_pos h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply sum_congr rfl
        intro x hx
        have := mem_range.mp hx
        simp [W,c,show s+x ≤ n by omega,Nat.sub_sub]
      _ = _ := sum_subset (range_mono (by omega)) fun x hx h' => by
        have := mem_range.mp hx
        simp only [mem_range] at h'
        simp [c,show ¬ s+x ≤ n by omega]
  · rw [c, if_neg h]
    symm
    exact sum_eq_zero fun x _ => by simp [c,show ¬ s+x ≤ n by omega]

open OMA.S_oeis_a000579 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000579.main := by
  intro n
  have base (s : ℕ) : c n s (U 1) = if s ≤ n then 1 else 0 := by
    simp [c,uc 0]
  have term (k l m : ℕ) :
      (if k+l+m ≤ n then (k:ℤ)*l*m else 0) =
        (k:ℤ)*((l:ℤ)*((m:ℤ)*c n (k+l+m) (U 1))) := by
    by_cases h : k+l+m ≤ n <;> simp [base,h,mul_assoc]
  have e : (weightedTripleSimplexSum n : ℤ) = c n 0 (W*(W*(W*U 1))) := by
    simp only [weightedTripleSimplexSum,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]
    simp_rw [term,← mul_sum,← conv] <;>
      simpa using (conv n 0 (W*(W*U 1))).symm
  have hw : W = X * U 2 := by
    ext i
    cases i <;> simp [W,coeff_succ_X_mul,uc 1,Nat.add_comm]
  have hu (a b : ℕ) : U a * U b = U (a+b) := by
    simp [U,invOneSubPow_add,Units.val_mul]
  have hf : W*(W*(W*U 1)) = X^3 * U 7 := by
    calc
      _ = X^3*(U 2*(U 2*(U 2*U 1))) := by rw [hw]; ring
      _ = _ := by rw [hu,hu,hu]
  rw [← Int.natCast_inj]
  rw [e,hf,c,if_pos (Nat.zero_le n),Nat.sub_zero,coeff_X_pow_mul']
  split_ifs with h
  · rw [uc 6]
    congr 2
    omega
  · simp [Nat.choose_eq_zero_of_lt (show n+3<6 by omega)]
