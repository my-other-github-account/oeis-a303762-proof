import Grels236
namespace A303762Cert
@[simp] theorem mem_bits {k x : Nat} : k ∈ bits x ↔ x.testBit k = true := by simp [bits]
theorem and_sub {x z : Nat} : z&&&x = z ↔ bits z ⊆ bits x := by
 constructor
 · intro h k hk
   have e := congrArg (fun t : Nat => t.testBit k) h
   simp only [Nat.testBit_and,mem_bits.mp hk,Bool.true_and] at e; exact mem_bits.mpr e
 · intro h; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]; cases e : z.testBit k with
   | false => simp
   | true => simp [mem_bits.mp (h (mem_bits.mpr e))]
def tog (x i : Nat) := x^^^2^i
theorem tog_eq_of_one {x y i} (h : x^^^y = 2^i) : y=tog x i := by rw [tog,← h,Nat.xor_xor_cancel_left]
theorem bits_off {x i} (hi : i ∈ bits x) : bits (tog x i) = (bits x).erase i := by
 ext j; by_cases h : i=j
 · subst j; simp [tog,Nat.testBit_xor,mem_bits.mp hi]
 · simp [tog,Nat.testBit_xor,Nat.testBit_two_pow,h,Ne.symm h]
theorem bits_on {x i} (hi : i ∉ bits x) : bits (tog x i) = insert i (bits x) := by
 ext j; by_cases h : i=j
 · subst j; have h' : x.testBit i = false := Bool.eq_false_iff.mpr (fun h => hi (mem_bits.mpr h));simp [tog,Nat.testBit_xor,h']
 · simp [tog,Nat.testBit_xor,Nat.testBit_two_pow,h,Ne.symm h]
theorem on_val {x i} (hi : i ∉ bits x) : tog x i = x+2^i := by
 have e := Finset.sum_toFinset_bitIndices_two_pow (tog x i)
 change (∑ j ∈ bits (tog x i), 2^j) = _ at e
 rw [bits_on hi,Finset.sum_insert hi] at e; simpa [bits,add_comm] using e.symm
theorem off_val {x i} (hi : i ∈ bits x) : tog x i + 2^i = x := by
 have e := Finset.sum_erase_add (bits x) (fun j => 2^j) hi
 rw [← bits_off hi] at e; simpa [bits] using e
theorem pnInc : StrictMono pn := Nat.nth_strictMono Nat.infinite_setOfPred_prime
theorem num_bound {x i} (hi : i ∈ bits x) : i < x+1 := by
 have h := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
 have : i < 2^i := Nat.lt_pow_self (by decide);omega
theorem bad_iff (x y z) : rawAccept (rawNat x y z) = true ↔ z≠x ∧ ((bits x ⊆ bits y ∧ bits z ⊆ bits x) ∨ (bits y ⊆ bits x ∧ bits z ⊆ bits x ∧ x^^^z < x^^^y) ∨ (bits x ⊆ bits y ∧ bits x ⊆ bits z ∧ min 2 (pop4 (x^^^z)) = 1 ∧ z<y)) := by
 have rev (a b : Nat) : a&&&b=b ↔ bits b ⊆ bits a := by rw [Nat.and_comm,and_sub]
 simp only [rawAccept,rawNat,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne,decide_eq_true_eq,and_sub,rev];tauto
end A303762Cert
