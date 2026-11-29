import StepTwo236
namespace A303762Cert
noncomputable def val (x : Nat) := enc (bits x)
theorem val_inj : Function.Injective val := by
 intro a b h; have e := enc_inj h
 simpa [bits] using congrArg (fun t : Finset ℕ => ∑ i ∈ t, (2:Nat)^i) e
theorem encode_target (x : Nat) : val x = OMA.S_oeis_a303762.A019565 x := by
 unfold val OMA.S_oeis_a303762.A019565
 have h : bits x = (Finset.range (x+1)).filter (fun k => x.testBit k = true) := by
   ext k;rw [Finset.mem_filter,Finset.mem_range];exact ⟨fun hh => ⟨num_bound hh,mem_bits.mp hh⟩,fun hh => mem_bits.mpr hh.2⟩
 rw [h]
@[simp] theorem val_zero : val 0 = 1 := by simp [val,bits,enc]
@[simp] theorem mem_val {l : List Nat} {z : Nat} : val z ∈ l.map val ↔ z ∈ l := by simp [List.mem_map,val_inj.eq_iff]
theorem val_dvd {x i} : pn i ∣ val x ↔ i ∈ bits x := by
 rw [val,enc,(Nat.prime_nth_prime i).prime.dvd_finsetProd_iff]
 constructor
 · rintro ⟨j,hj,hd⟩; have h := (Nat.prime_nth_prime j).dvd_iff_eq (Nat.prime_nth_prime i).ne_one |>.mp hd
   exact pnInc.injective h ▸ hj
 · intro h;exact ⟨i,h,dvd_refl _⟩
theorem val_on {x i} (h : i ∉ bits x) : val (tog x i) = pn i * val x := by rw [val,bits_on h,enc,Finset.prod_insert h];rfl
theorem val_off_dvd {x i} (h : i ∈ bits x) : val (tog x i) ∣ val x := by
 unfold val;rw [bits_off h]; exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
theorem val_pos (x : Nat) : 0<val x := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
theorem val_divisors {x d} (hn : d ∣ val x) : ∃ z, bits z ⊆ bits x ∧ val z = d := by
 obtain ⟨t,ht,he⟩ := enc_divisor hn
 refine ⟨∑ i ∈ t, 2^i,?_,?_⟩
 · simpa [bits] using ht
 · simpa [val,bits] using he
noncomputable def dset (x : Nat) (l : List Nat) := (Nat.divisors (val x)).filter (· ∉ l.map val)
def adm (x : Nat) (l : List Nat) := {p : ℕ | p.Prime ∧ ¬p ∣ val x ∧ p*val x ∉ l.map val}
theorem stepOne {l x y} (hh : Hist l x) (hs : Step x y) (hd : l.headD 0=x) : OMA.S_oeis_a303762.step1 (l.map val) = val y :: l.map val := by
 have he : (l.map val).headD 1 = val x := by rw [← val_zero,List.headD_map,hd]
 unfold OMA.S_oeis_a303762.step1; simp only [he]; change (if h : (dset x l).Nonempty then _ else sInf (adm x l) * val x :: _) = _
 obtain ⟨i,hi⟩ := step_one hs; obtain rfl := tog_eq_of_one hi
 by_cases hb : i ∈ bits x
 · have hm : val (tog x i) ∈ dset x l := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨val_off_dvd hb,(val_pos x).ne'⟩,fun h => fresh hs hh (mem_val.mp h)⟩
   rw [dif_pos ⟨_,hm⟩]; congr 1; apply le_antisymm _ (Finset.le_max' _ _ hm)
   have hf := Finset.mem_filter.mp (Finset.max'_mem _ ⟨_,hm⟩)
   obtain ⟨z,hz,hze⟩ := val_divisors (Nat.mem_divisors.mp hf.1).1
   rw [← hze] at hf ⊢; exact weight_off hh hb hs hz (fun h => hf.2 (mem_val.mpr h))
 · have hn : ¬(dset x l).Nonempty := by
     rintro ⟨d,hd⟩; obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
     obtain ⟨z,hz,rfl⟩ := val_divisors (Nat.mem_divisors.mp h1).1
     exact h2 (mem_val.mpr (earlier_on_sub hh hb hs hz))
   have hm : pn i ∈ adm x l := ⟨Nat.prime_nth_prime _,fun h => hb (val_dvd.mp h),by rw [← val_on hb];exact fun h => fresh hs hh (mem_val.mp h)⟩
   have hinf : sInf (adm x l) = pn i := by
     refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨_,hm⟩ ?_)
     intro p hp; obtain ⟨pp,hnp,hf⟩ := hp
     let j := Nat.count Nat.Prime p; have ej : pn j = p := Nat.nth_count pp
     rw [← ej] at hnp hf ⊢; apply pnInc.monotone; by_contra! hj
     have hhj : j ∉ bits x := fun h => hnp (val_dvd.mpr h)
     rw [← val_on hhj] at hf; exact hf (mem_val.mpr (earlier_on_smaller hh hb hs hhj hj))
   rw [dif_neg hn,hinf,val_on hb]
end A303762Cert
