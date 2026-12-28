import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row916 : Erdos1011Row := ⟨[(68, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row917 : Erdos1011Row := ⟨[(78, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row921 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row923 : Erdos1011Row := ⟨[(68, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row924 : Erdos1011Row := ⟨[(78, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row930 : Erdos1011Row := ⟨[(68, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row931 : Erdos1011Row := ⟨[(78, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row935 : Erdos1011Row := ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row937 : Erdos1011Row := ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row938 : Erdos1011Row := ⟨[(78, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row943 : Erdos1011Row := ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row946 : Erdos1011Row := ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row916,n41SharedConditionalS10A5L5R509J229T2Kind0Row917,n41SharedConditionalS10A5L5R509J229T2Kind0Row921,n41SharedConditionalS10A5L5R509J229T2Kind0Row923,n41SharedConditionalS10A5L5R509J229T2Kind0Row924,n41SharedConditionalS10A5L5R509J229T2Kind0Row930,n41SharedConditionalS10A5L5R509J229T2Kind0Row931,n41SharedConditionalS10A5L5R509J229T2Kind0Row935,n41SharedConditionalS10A5L5R509J229T2Kind0Row937,n41SharedConditionalS10A5L5R509J229T2Kind0Row938,n41SharedConditionalS10A5L5R509J229T2Kind0Row943,n41SharedConditionalS10A5L5R509J229T2Kind0Row946]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [916, 917, 921, 923, 924, 930, 931, 935, 937, 938, 943, 946] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row916_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row916 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row916_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row917_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row917 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row917_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row921_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row921 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row921_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row923_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row923 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row923_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row924_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row924 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row924_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row930_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row930 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row930_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row931_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row931 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row931_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row935_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row935 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row935_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row937_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row937 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row937_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row938_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row938 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row938_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row943_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row943 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row943_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row946_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row946 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row946_sub
end ProofLab.Erdos1011N41
