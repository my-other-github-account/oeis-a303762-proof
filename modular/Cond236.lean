import Bits236
namespace A303762Cert
def Hist (l : List Nat) (x : Nat) : Prop := ∀ z, z ∈ l ↔ Before z x ∨ z=x
theorem fresh {x y} (hs : Step x y) {l} (hh : Hist l x) : y ∉ l := by
 intro hy; exact diagNo y ((before_step hs y).mpr ((hh y).mp hy))
theorem hist_extend {x y} (hs : Step x y) {l} (hh : Hist l x) : Hist (y::l) y := by
 intro z; rw [List.mem_cons,hh,before_step hs]; tauto
theorem hist_mem_bad {l x y z} (hh : Hist l x) (hs : Step x y) (hb : rawAccept (rawNat x y z) = true) : z ∈ l := (hh z).mpr (.inl (earlier_of_bad hs z hb))
theorem earlier_on_sub {l x i z} (hh : Hist l x) (hi : i ∉ bits x) (hs : Step x (tog x i)) (hz : bits z ⊆ bits x) : z ∈ l := by
 by_cases e : z=x
 · exact (hh z).mpr (.inr e)
 apply hist_mem_bad hh hs; apply (bad_iff ..).mpr
 exact ⟨e,.inl ⟨bits_on hi ▸ Finset.subset_insert _ _,hz⟩⟩
theorem earlier_on_smaller {l x i j} (hh : Hist l x) (hi : i ∉ bits x) (hs : Step x (tog x i)) (hj : j ∉ bits x) (hji : j < i) : tog x j ∈ l := by
 have hpow : 2^j < 2^i := Nat.pow_lt_pow_right (by decide) hji
 have hneq : tog x j ≠ x := by rw [on_val hj]; have := Nat.two_pow_pos j; omega
 apply hist_mem_bad hh hs; apply (bad_iff ..).mpr
 refine ⟨hneq,.inr (.inr ⟨bits_on hi ▸ Finset.subset_insert _ _,bits_on hj ▸ Finset.subset_insert _ _,?_,?_⟩)⟩
 · simp [tog,Nat.xor_xor_cancel_left,pop4]
 · rw [on_val hj,on_val hi]; omega
theorem smaller_off {l x i z} (hh : Hist l x) (hi : i ∈ bits x) (hs : Step x (tog x i)) (hz : bits z ⊆ bits x) (hf : z ∉ l) : 2^i ≤ x^^^z := by
 by_contra! h
 have e : z≠x := fun h' => hf ((hh z).mpr (.inr h'))
 apply hf (hist_mem_bad hh hs ((bad_iff ..).mpr ⟨e,.inr (.inl ⟨bits_off hi ▸ Finset.erase_subset _ _,hz,?_⟩)⟩));simpa [tog,Nat.xor_xor_cancel_left] using h
theorem weight_off {l x i z} (hh : Hist l x) (hi : i ∈ bits x) (hs : Step x (tog x i)) (hz : bits z ⊆ bits x) (hf : z ∉ l) : enc (bits z) ≤ enc (bits (tog x i)) := by
 obtain ⟨j,hj,he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (smaller_off hh hi hs hz hf)
 rw [Nat.testBit_xor] at he
 have hm : j ∈ bits x ∧ j ∉ bits z := by
   have hzx : j ∈ bits z → j ∈ bits x := fun hh => hz hh
   by_cases hx : j ∈ bits x <;> by_cases h : j ∈ bits z <;> simp_all [mem_bits]
 rw [bits_off hi];exact weight_bound pn (fun k => (Nat.prime_nth_prime k).pos) pnInc.monotone hz hi hm.1 hm.2 hj
end A303762Cert
