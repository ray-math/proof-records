import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row697 : Erdos1011Row := ⟨[(36, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row700 : Erdos1011Row := ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row701 : Erdos1011Row := ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row703 : Erdos1011Row := ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row706 : Erdos1011Row := ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row707 : Erdos1011Row := ⟨[(35, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row708 : Erdos1011Row := ⟨[(36, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row711 : Erdos1011Row := ⟨[(58, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row712 : Erdos1011Row := ⟨[(68, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row715 : Erdos1011Row := ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row716 : Erdos1011Row := ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row718 : Erdos1011Row := ⟨[(35, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row697,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row700,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row701,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row703,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row706,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row707,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row708,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row711,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row712,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row715,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row716,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row718]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [697, 700, 701, 703, 706, 707, 708, 711, 712, 715, 716, 718] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row697_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row697 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row697_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row700_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row700 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row700_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row701_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row701 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row701_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row703_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row703 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row703_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row706_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row706 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row706_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row707_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row707 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row707_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row708_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row708 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row708_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row711_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row711 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row711_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row712_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row712 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row712_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row715_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row715 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row715_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row716_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row716 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row716_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row718_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row718 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row718_sub
end ProofLab.Erdos1011N41
