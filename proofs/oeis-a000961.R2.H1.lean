import OMAReductions.R_oeis_a000961_R2

-- Exact H1 of reduction by @IvanTrendafilov; induction using Jacobi reciprocity.
open Finset ZMod

private def d (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
private def v (S : Finset ℕ) : ℤ := -(∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ))
private def t (S : Finset ℕ) : ℕ := (S.filter fun p => p % 4 = 3).card

private theorem di {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) : d (insert p S)=p*d S := by
  simp [d,prod_insert hp]

private theorem vi {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) : v (insert p S)=(p:ℤ)*v S-d S := by
  unfold v
  rw [sum_insert hp,erase_insert hp]
  have h : (∑ q ∈ S, ∏ r ∈ (insert p S).erase q, (r:ℤ)) =
      ∑ q ∈ S, (p:ℤ)*(∏ r ∈ S.erase q, (r:ℤ)) := by
    apply sum_congr rfl
    intro q hq
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hq hp).symm,prod_insert (fun h=>hp (mem_of_mem_erase h))]
  rw [h,←mul_sum,d,Nat.cast_prod]
  ring

private theorem ti {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) : t (insert p S)=t S+(if p%4=3 then 1 else 0) := by
  by_cases h : p%4=3 <;> simp [t,filter_insert,h,hp]

theorem OMA.solution : OMA.R_oeis_a000961_R2.H1 := by
  have aux (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ Odd p) :
      Odd (d S) ∧ χ₄ (d S) = (-1:ℤ)^t S ∧
        jacobiSym (v S) (d S)=(-1:ℤ)^(t S+1).choose 2 := by
    induction S using Finset.induction_on with
    | empty => simp [d,v,t]
    | @insert p S hp ih =>
      obtain ⟨pp,po⟩ := hs p (mem_insert_self _ _)
      have hs' : ∀ q ∈ S, q.Prime ∧ Odd q := fun q hq => hs q (mem_insert_of_mem hq)
      obtain ⟨od,ch,ij⟩ := ih hs'
      have cp : p.Coprime (d S) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes pp (hs' q hq).1).2 (ne_of_mem_of_not_mem hq hp).symm
      have sq : jacobiSym (p:ℤ) (d S)^2=1 := by
        apply jacobiSym.sq_one
        rwa [Int.gcd_natCast_natCast]
      have qm : jacobiSym (d S:ℤ) p = jacobiSym (-1) p ^ t S * jacobiSym (p:ℤ) (d S) := by
        rw [jacobiSym.quadratic_reciprocity' od po,qrSign.symm po od,qrSign,ch,jacobiSym.pow_left]
      have modp : (p:ℤ)*v S-d S ≡ -(d S:ℤ) [ZMOD (p:ℤ)] := by
        rw [Int.modEq_iff_dvd]
        rw [show -(d S:ℤ)-((p:ℤ)*v S-d S) = -((p:ℤ)*v S) by ring]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      have modd : (p:ℤ)*v S-d S ≡ (p:ℤ)*v S [ZMOD (d S:ℤ)] := by
        rw [Int.modEq_iff_dvd]
        rw [show (p:ℤ)*v S-((p:ℤ)*v S-d S) = (d S:ℤ) by ring]
      have dn : d S ≠ 0 := by obtain ⟨k,hk⟩ := od; omega
      have j : jacobiSym (v (insert p S)) (d (insert p S)) =
          jacobiSym (-1) p ^ (t S+1) * jacobiSym (v S) (d S) := by
        rw [vi hp,di hp,jacobiSym.mul_right' _ pp.ne_zero dn,
          jacobiSym.mod_left' modp,jacobiSym.mod_left' modd,neg_eq_neg_one_mul,
          jacobiSym.mul_left,qm,jacobiSym.mul_left,pow_succ]
        linear_combination jacobiSym (-1) p ^ (t S) * jacobiSym (-1) p * jacobiSym (v S) (d S) * sq
      refine ⟨by rw [di hp]; exact po.mul od, ?_, ?_⟩
      · rw [di hp,Nat.cast_mul,map_mul,ch,ti hp]
        rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp po) with h|h
        · simp [h,χ₄_nat_one_mod_four h]
        · simp [h,χ₄_nat_three_mod_four h,pow_succ,mul_comm]
      · rw [j,ij,jacobiSym.at_neg_one po,ti hp]
        rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp po) with h|h
        · simp [h,χ₄_nat_one_mod_four h]
        · simp only [h,if_true,χ₄_nat_three_mod_four h,←pow_add]
          rw [Nat.choose_succ_succ' (t S+1) 1,Nat.choose_one_right]
  intro S hs
  exact (aux S hs).2.2
