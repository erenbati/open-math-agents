import OMAStatements.S_oeis_a001277

-- Direct recursion, avoiding the inclusion-exclusion closed form in
-- incumbent 6e2a3f825c581ea119a10c3ed22afa4aee0abdd4.
open OMA.S_oeis_a001277 Finset

private def D (n : ℕ) : ℤ := avoid n n

private theorem ar (r b : ℕ) : avoid r (b+1)=avoid r b-avoid (r-1) b := rfl

private theorem aux (b r : ℕ) (h : b≤r) :
    avoid (r+1) b = ((r:ℤ)+1)*avoid r b+(b:ℤ)*avoid (r-1) (b-1) := by
  induction b generalizing r with
  | zero => simp [avoid,Nat.factorial_succ,Nat.cast_add,Nat.cast_mul]
  | succ b ih =>
    obtain ⟨s,rfl⟩ : ∃ s, r=s+1 := ⟨r-1,by omega⟩
    have e := ih (s+1) (by omega)
    have f := ih s (by omega)
    cases b with
    | zero => simp [avoid,Nat.factorial_succ,Nat.cast_add,Nat.cast_mul] at e f ⊢; linarith
    | succ b =>
      simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one] at e f ⊢
      rw [ar (s+1+1) (b+1),ar (s+1) (b+1),ar s b]
      simp only [Nat.add_sub_cancel]
      simp only [ar s b] at e f ⊢
      linear_combination e-f

private theorem off (n : ℕ) : avoid (n+1) n=D (n+1)+D n := by
  unfold D
  rw [ar (n+1) n,Nat.add_sub_cancel]
  ring

private theorem recD (n : ℕ) : D (n+2)=((n:ℤ)+1)*(D (n+1)+D n) := by
  have h := aux (n+1) (n+1) (le_refl _)
  rw [off (n+1),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
  change D (n+2)+D (n+1)=((n:ℤ)+1+1)*D (n+1)+((n:ℤ)+1)*D n at h
  linarith

private theorem sign (n : ℕ) : D (n+1)=((n:ℤ)+1)*D n+(-1)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [recD,pow_succ,Nat.cast_succ]
    linear_combination -ih

private theorem ae (n : ℕ) : a n = ∑ j ∈ Ico 1 n, D (j+1) := by
  unfold a
  let G (m : ℕ) : ℤ := ∑ _ ∈ range m, avoid m (m-1)
  have h := sum_Ico_reflect G 1 (m:=n) (n:=n) (by omega)
  rw [show n+1-n=1 by omega,show n+1-1=n by omega] at h
  change (∑ k ∈ Ico 1 n,G (n-k))=_
  rw [h]
  apply sum_congr rfl
  intro j hj
  obtain ⟨k,rfl⟩ : ∃ k,j=k+1 := ⟨j-1,by have := (mem_Ico.mp hj).1; omega⟩
  simp only [G,sum_const,card_range,nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [off,recD]

private theorem asucc (n : ℕ) : a (n+1)=a n+D (n+1) := by
  rw [ae,ae]
  cases n with
  | zero => decide
  | succ n => exact sum_Ico_succ_top (by omega) _

private theorem fsucc (n : ℕ) : fixedBlock (n+1)=fixedBlock n+((n:ℤ)+1)*D n := by
  unfold fixedBlock D
  rw [sum_range_succ,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]

theorem OMA.solution : type_of% @OMA.S_oeis_a001277.main := by
  have h (n : ℕ) : 2*(a n-fixedBlock n)=(-1:ℤ)^n-1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [asucc,fsucc,sign,pow_succ]; linarith
  refine ⟨fun n _=>?_,fun n hn=>?_⟩
  · have e := h n
    rcases Nat.even_or_odd n with he|ho
    · rw [if_pos he,Even.neg_one_pow he] at *; omega
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho),Odd.neg_one_pow ho] at *; omega
  · obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
    simp only [show k+5-1=k+4 by omega,show k+5-3=k+2 by omega,Nat.cast_add,Nat.cast_ofNat]
    have e := asucc (k+4)
    have f := asucc (k+3)
    have g := asucc (k+2)
    have r := recD (k+3)
    push_cast at r
    linear_combination e-((k:ℤ)+4)*(f+g)+r
