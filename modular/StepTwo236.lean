import TargetDefs
import Cond236
namespace A303762Cert
theorem index_bound {l x i} (hh : Hist l x) (hi : i ∉ bits x) (hs : Step x (tog x i)) : i < x+l.length+2 := by
 by_contra! hf
 let f := fun j : ℕ => x + 2^(x+j+1)
 have inj : Function.Injective f := by intro a b h; have e : 2^(x+a+1)=2^(x+b+1) := Nat.add_left_cancel h; have := Nat.pow_right_injective (by decide : 2 ≤ 2) e;omega
 have sub : (Finset.range (l.length+1)).image f ⊆ l.toFinset := by
   intro v hv; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv; rw [Finset.mem_range] at hj
   have hnot : x+j+1 ∉ bits x := fun h => by have := num_bound h;omega
   have hmem := earlier_on_smaller hh hi hs hnot (by omega)
   rw [on_val hnot] at hmem; exact List.mem_toFinset.mpr hmem
 have hc := Finset.card_le_card sub; rw [Finset.card_image_of_injective _ inj,Finset.card_range] at hc
 have := List.toFinset_card_le l;omega

def candidates (x : Nat) (l : List Nat) (b : Bool) := (((Finset.range (x+l.length+2)).filter (fun k => x.testBit k = b)).image (tog x)).filter (· ∉ l)
theorem cand_iff {x l b z} : z ∈ candidates x l b ↔ (∃ k, k < x+l.length+2 ∧ x.testBit k = b ∧ tog x k = z) ∧ z ∉ l := by simp [candidates];aesop

theorem stepTwo {x y l} (hh : Hist l x) (hs : Step x y) (hd : l.headD 0=x) : OMA.S_oeis_a303762.step2 l = y :: l := by
 obtain ⟨i,hi⟩ := step_one hs
 obtain rfl := tog_eq_of_one hi
 unfold OMA.S_oeis_a303762.step2
 change (if h : (candidates (l.headD 0) l true).Nonempty then _ else if h : (candidates (l.headD 0) l false).Nonempty then _ else l) = _
 rw [hd]
 by_cases hb : i ∈ bits x
 · have hmem : tog x i ∈ candidates x l true := cand_iff.mpr ⟨⟨i,by have := num_bound hb;omega,mem_bits.mp hb,rfl⟩,fresh hs hh⟩
   rw [dif_pos ⟨_,hmem⟩]; congr 1
   apply le_antisymm _ (Finset.le_max' _ _ hmem)
   obtain ⟨⟨j,_,hjb,he⟩,hf⟩ := cand_iff.mp (Finset.max'_mem _ ⟨_,hmem⟩)
   rw [← he] at hf ⊢; have hj := mem_bits.mpr hjb
   have hc := smaller_off hh hb hs (bits_off hj ▸ Finset.erase_subset _ _) hf
   simp only [tog,Nat.xor_xor_cancel_left] at hc
   have ha := off_val hb; have hb' := off_val hj; omega
 · have hfalse : x.testBit i = false := Bool.eq_false_iff.mpr (fun h => hb (mem_bits.mpr h))
   have hn : ¬(candidates x l true).Nonempty := by
     rintro ⟨z,hz⟩;obtain ⟨⟨j,_,ht,rfl⟩,hf⟩ := cand_iff.mp hz
     exact hf (earlier_on_sub hh hb hs (bits_off (mem_bits.mpr ht) ▸ Finset.erase_subset _ _))
   have hmem : tog x i ∈ candidates x l false := cand_iff.mpr ⟨⟨i,index_bound hh hb hs,hfalse,rfl⟩,fresh hs hh⟩
   rw [dif_neg hn,dif_pos ⟨_,hmem⟩];congr 1
   apply le_antisymm (Finset.min'_le _ _ hmem)
   obtain ⟨⟨j,_,hjb,he⟩,hf⟩ := cand_iff.mp (Finset.min'_mem _ ⟨_,hmem⟩)
   rw [← he] at hf ⊢; have hj : j ∉ bits x := fun h => by have := mem_bits.mp h; simp_all
   have hji : i ≤ j := le_of_not_gt (fun h => hf (earlier_on_smaller hh hb hs hj h))
   rw [on_val hb,on_val hj]; gcongr <;> decide
end A303762Cert
