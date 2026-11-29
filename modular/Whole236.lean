import StepOne236
namespace A303762Cert
open OMA.S_oeis_a303762
private theorem loop (n : Nat) : ∃ l : List Nat, step2^[n] [0] = l ∧ step1^[n] [1] = l.map val ∧ Hist l (l.headD 0) ∧ ∃ y, Step (l.headD 0) y := by
 induction n with
 | zero =>
   refine ⟨[0],rfl,by simp,?_,1,startRel⟩
   intro z; simp [atZeroNo]
 | succ n ih =>
   obtain ⟨l,h2,h1,hh,y,hs⟩ := ih
   refine ⟨y::l,?_,?_,hist_extend hs hh,nextRel hs⟩
   · rw [Function.iterate_succ_apply',h2,stepTwo hh hs rfl]
   · rw [Function.iterate_succ_apply',h1,stepOne hh hs rfl];rfl
theorem solved (n : Nat) : a n = A019565 (b n) := by
 obtain ⟨l,h2,h1,_⟩ := loop n
 unfold a b; rw [h2,h1,← val_zero,List.headD_map,encode_target]
end A303762Cert
